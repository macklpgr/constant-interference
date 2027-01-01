import Quotients

/-! From average power to the finite entropy bounds on the cube. -/
noncomputable section
namespace Channel
open Real Finset
open scoped Classical

variable {Ω I S T J R : Type} [Fintype Ω] [Fintype I] [Fintype S] [Fintype T]
  [Fintype J]

private theorem floor_shift (x c : ℝ) :
    ⌊x+c⌋ = ⌊x⌋ + ⌊c⌋ ∨ ⌊x+c⌋ = ⌊x⌋ + ⌊c⌋ + 1 := by
  have lo : ⌊x⌋ + ⌊c⌋ ≤ ⌊x+c⌋ := by
    apply Int.le_floor.mpr
    rw [Int.cast_add]
    exact add_le_add (Int.floor_le _) (Int.floor_le _)
  have hi : ⌊x+c⌋ < ⌊x⌋ + ⌊c⌋ + 2 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one x, Int.lt_floor_add_one c]
  omega

/-- One carry bit per shifted output, in addition to the side information. -/
theorem Law.H_shift (P : Law Ω) (x y : Ω → S → ℝ) (u : Ω → I → ℝ) (A : ℝ)
    (hp : ∑ w, P.w w * ∑ i, (u w i)^2 ≤ A)
    (c : (I → ℤ) → S → ℝ)
    (he : ∀ w j, y w j = x w j + c (fun i => ⌊u w i⌋) j) :
    P.H (fun w j => ⌊y w j⌋) ≤ P.H (fun w j => ⌊x w j⌋) +
      (A + 4 * Fintype.card I + Fintype.card S) := by
  let g := fun w j => ⌊x w j⌋
  let q := fun w i => ⌊u w i⌋
  have h (j : S) : Choices 2 (fun w => ⌊y w j⌋) (fun w => (g w,q w)) := by
    rintro ⟨b,v⟩
    let m := b j + ⌊c v j⌋
    refine ⟨{m,m+1},card_le_two,fun w hw => ?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hw
    simp only [he, mem_insert, mem_singleton]
    exact floor_shift _ _
  have hall := Choices.family (k := fun _ => 2) h
  rw [prod_const, card_univ] at hall
  have ha := P.H_le (by positivity) hall
  have bits : Law.bits (2 ^ Fintype.card S) = Fintype.card S := by
    rw [Law.bits, Nat.cast_pow, Nat.cast_ofNat, log_pow,
      mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  rw [bits] at ha
  exact ha.trans ((add_le_add (P.H_quotients g u A hp) le_rfl).trans (by rw [add_assoc]))

/-- The nonnegative remainder, including for negative inputs. -/
def remainder (n : ℕ) (x : ℝ) : Window (2^n) :=
  ⟨Int.fract (x / (2:ℝ)^n) * (2:ℝ)^n, by
    constructor
    · exact mul_nonneg (Int.fract_nonneg _) (by positivity)
    · push_cast
      exact mul_le_of_le_one_left (by positivity) (Int.fract_lt_one _).le⟩

theorem decompose (n : ℕ) (x : ℝ) : x = (remainder n x : ℝ) +
    (⌊x / (2:ℝ)^n⌋ : ℝ) * (2:ℝ)^n := by
  change x = Int.fract _ * _ + _
  rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ (by positivity)]

def reduced (n : ℕ) (x : Ω → T → J → ℝ) (w : Ω) (t : T) (j : J) :=
  remainder n (x w t j)

def rawGrid (a : R → J → ℝ) (x : Ω → T → J → ℝ) (rows : S → R)
    (w : Ω) (p : S × T) := binOf (a (rows p.1)) (x w p.2)

/-- Aggregate expected block energy in units of 2^(2n). -/
def power (P : Law Ω) (n : ℕ) (x : Ω → T → J → ℝ) :=
  ∑ w, P.w w * ∑ p : T × J, (x w p.1 p.2 / (2:ℝ)^n)^2

theorem Law.reduction (P : Law Ω) (n : ℕ) (a : R → J → ℝ)
    (x : Ω → T → J → ℝ) (rows : S → R) {A : ℝ}
    (hp : power P n x ≤ A * Fintype.card T) :
    |P.H (rawGrid a x rows) - P.H (grid (bins a (2^n)) (reduced n x) rows)| ≤
      (Fintype.card T : ℝ) * (A + 4 * Fintype.card J + Fintype.card S) := by
  let u := fun w (p : T × J) => x w p.1 p.2 / (2:ℝ)^n
  let y := fun w (p : S × T) => dot (a (rows p.1)) (x w p.2)
  let r := fun w (p : S × T) => dot (a (rows p.1))
    (fun j => (reduced n x w p.2 j : ℝ))
  let c := fun (q : T × J → ℤ) (p : S × T) => dot (a (rows p.1))
    (fun j => (q (p.2,j) : ℝ) * (2:ℝ)^n)
  have he (w : Ω) (p : S × T) : y w p = r w p + c (fun i => ⌊u w i⌋) p := by
    simp only [y,r,c,dot,reduced,u,← sum_add_distrib,← mul_add]
    exact sum_congr rfl fun j _ => congrArg (a (rows p.1) j * ·) (decompose _ _)
  have h₁ := P.H_shift r y u _ hp c he
  have h₂ := P.H_shift y r u _ hp (fun q p => - c q p) (by
    intro w p
    rw [he, add_neg_cancel_right])
  rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul] at h₁ h₂
  change |P.H (fun w p => ⌊y w p⌋) - P.H (fun w p => ⌊r w p⌋)| ≤ _
  rw [abs_le]
  constructor <;> linarith

omit [Fintype J] in
/-- Userwise preprocessing and compression preserve independence, even
when a user's entire time series and all its coordinates are dependent. -/
theorem Law.Independent.pack_remainders {U : Type} [Fintype U]
    {P : Law Ω} {z : Ω → U → T → J → ℝ} (h : P.Independent z)
    (n : ℕ) (f : Window (2^n) → ℝ) (w : T → ℝ) :
    P.Independent (fun ω u j => dot w (fun t => f (remainder n (z ω u t j)))) :=
  h.pack_users (f ∘ remainder n) w

/-- Starting with arbitrary finite blocks under an aggregate power budget,
the same packed inputs work for every receiver and choice of row lists. -/
theorem power_comparison [Fintype R] (a : R → J → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ C n₀ U : ℕ, 0 < C ∧ 0 < U ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (f : Window (2^n) → ℝ) (K : ℕ), 0 < K ∧ Law.bits K ≤ ε*n ∧
      Encoding a (bins a (2^n)) f K C ∧
      ∀ (Ω T : Type) [Fintype Ω] [Fintype T] (x : Ω → T → J → ℝ),
      ∃ w : T → ℝ, ∀ (P : Law Ω) (A : ℝ), power P n x ≤ A * Fintype.card T →
      let y := pack f w (reduced n x)
      (∀ (S : Type) [Fintype S] (total interf : S → R),
        P.H (rawGrid a x total) - P.H (rawGrid a x interf) ≤
        P.H (observed a y total) - P.H (observed a y interf) +
        (Fintype.card T : ℝ) * (Fintype.card S * (Law.bits C + ε*n) +
          2 * (A + 4 * Fintype.card J + Fintype.card S))) ∧
      (∀ r, P.H (fun ω => dot (a r) (y ω)) ≤
        Fintype.card T * ((n : ℝ) + Law.bits U + ε*n)) := by
  obtain ⟨C,n₀,U,hc,hu,h⟩ := real_comparison a he
  refine ⟨C,n₀,U,hc,hu,fun n hn => ?_⟩
  obtain ⟨f,K,hk,hr,hf,hb⟩ := h n hn
  refine ⟨f,K,hk,hr,hf,?_⟩
  intro Ω T _ _ x
  obtain ⟨w,hw⟩ := hb Ω T (reduced n x)
  refine ⟨w,fun P A hp => ⟨?_,(hw P).2⟩⟩
  intro S _ total interf
  have ht := (abs_le.mp (P.reduction n a x total hp)).2
  have hi := (abs_le.mp (P.reduction n a x interf hp)).1
  linarith only [ht,hi,(hw P).1 S total interf]

end Channel

#print axioms Channel.Law.reduction
#print axioms Channel.Law.Independent.pack_remainders
#print axioms Channel.power_comparison
