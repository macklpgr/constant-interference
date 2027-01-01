import Audience
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Channel
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Reduction

noncomputable section
namespace Channel
open Finset Real
open scoped Classical
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]

def productLaw [DecidableEq I] (p : ∀ i, Law (A i)) : Law (∀ i, A i) where
  w x := ∏ i, (p i).w (x i)
  nonneg x := prod_nonneg fun i _ => (p i).nonneg _
  total := by rw [← Fintype.prod_sum]; simp [Law.total]

theorem productLaw_marginal [DecidableEq I] (p : ∀ i, Law (A i)) (i : I) (f : A i → ℝ) :
    ∑ x, (productLaw p).w x * f (x i) = ∑ a, (p i).w a * f a := by
  let g : ∀ j, A j → ℝ := Function.update (fun _ _ => 1) i f
  have he (x : ∀ j, A j) : (∏ j, g j (x j)) = f (x i) := by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hj
      simp [g,hj]
    simp
  simp only [productLaw, ← he, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => (p j).w b * g j b)]
  rw [prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g,hj,Law.total]
  simp

/-- Exchanging one user's draw between two independent copies. -/
theorem productLaw_split [DecidableEq I] (p : ∀ i, Law (A i)) (i : I)
    (f : A i → ℝ) (g : (∀ j, A j) → ℝ)
    (hg : ∀ x y, (∀ j, j ≠ i → x j = y j) → g x = g y) :
    let P := productLaw p
    ∑ x, P.w x * (f (x i) * g x) =
      (∑ x, P.w x * f (x i)) * ∑ x, P.w x * g x := by
  intro P
  let X := ∀ j, A j
  let e : X × X → X × X := fun z =>
    (Function.update z.1 i (z.2 i), Function.update z.2 i (z.1 i))
  have invol : Function.Involutive e := by
    intro z
    simp [e]
  have hw (z : X × X) : P.w (e z).1 * P.w (e z).2 = P.w z.1 * P.w z.2 := by
    simp only [P,productLaw, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j; simp [e,mul_comm]
    simp [e,h]
  let F := fun z : X × X => P.w z.1 * f (z.1 i) * (P.w z.2 * g z.2)
  have ha (z : X × X) : F (e z) = P.w z.1 * (P.w z.2 * (f (z.2 i) * g z.2)) := by
    have hb : g (e z).2 = g z.2 := hg _ _ fun j h => by simp [e,h]
    unfold F
    rw [hb, show (e z).1 i = z.2 i by simp [e]]
    linear_combination f (z.2 i) * g z.2 * hw z
  have he := Equiv.sum_comp (invol.toPerm) F
  change ∑ z, F (e z) = ∑ z, F z at he
  simp only [ha, Fintype.sum_prod_type] at he
  simp only [F, ← mul_sum] at he
  rw [← sum_mul, P.total, one_mul, ← sum_mul] at he
  exact he

theorem Law.H_indep {Ω B C : Type} [Fintype Ω] (P : Law Ω) (f : Ω → B) (g : Ω → C)
    (h : ∀ x, P.mass (fun y => (f y,g y)) (f x,g x) =
      P.mass f (f x) * P.mass g (g x)) :
    P.H (fun y => (f y,g y)) = P.H f + P.H g := by
  unfold H
  rw [← add_div, ← neg_add, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rcases (P.nonneg x).eq_or_lt with e|e
  · rw [← e]; simp
  rw [h,log_mul (e.trans_le (P.mass_ge f x)).ne' (e.trans_le (P.mass_ge g x)).ne',mul_add]

theorem entropy_split [DecidableEq I] {B : Type} (p : ∀ i, Law (A i)) (i : I)
    (g : (∀ j, A j) → B) (hg : ∀ x y, (∀ j, j ≠ i → x j = y j) → g x = g y) :
    let P := productLaw p
    P.H (fun x => (x i,g x)) = P.H (fun x => x i) + P.H g := by
  intro P
  apply Law.H_indep
  intro x
  have h := productLaw_split p i (fun a => if a = x i then 1 else 0)
    (fun y => if g y = g x then 1 else 0) (fun y z hy => by rw [hg y z hy])
  simp [Law.mass,sum_filter,ite_and, P] at h ⊢
  refine Eq.trans ?_ h
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> rfl

end Channel
end


noncomputable section
namespace Channel
open Finset Real
open scoped Classical

variable {I : Type} [Fintype I] {s r : I → ℕ}
abbrev Ports (s : I → ℕ) := Σ i, Fin (s i)
abbrev Gains (s r : I → ℕ) := Ports r → Ports s → ℝ

def forms (a : Gains s r) (l : Ports r × Bool) (j : Ports s) :=
  if l.2 = true ∨ j.1 ≠ l.1.1 then a l.1 j else 0

def rows (r : I → ℕ) (i : I) (b : Bool) (l : Fin (r i)) : Ports r × Bool := (⟨i,l⟩,b)

structure Source (s : I → ℕ) where
  alphabet : I → Type
  [finite : ∀ i, Fintype (alphabet i)]
  prob : ∀ i, Law (alphabet i)
  send : ∀ i, alphabet i → Fin (s i) → ℝ

attribute [instance] Source.finite

namespace Source
abbrev Space (w : Source s) := ∀ i, w.alphabet i
def law (w : Source s) := productLaw w.prob
def array (w : Source s) (x : w.Space) (j : Ports s) := w.send j.1 (x j.1) j.2

variable (w : Source s) (a : Gains s r)
def signal (i : I) (b : Bool) := observed (forms a) w.array (rows r i b)
def gain (i : I) := w.law.H (w.signal a i true) - w.law.H (w.signal a i false)
def scalar (l : Ports r) (x : w.Space) := dot (a l) (w.array x)
def peak := (insert 0 (univ.image (fun l => w.law.H (w.scalar a l)))).max' (by simp)
def corner (i : I) := w.gain a i / w.peak a

theorem peak_pos : 0 ≤ w.peak a := le_max' _ _ (mem_insert_self _ _)
theorem peak_le {d : ℝ} (hd : 0 ≤ d) (h : ∀ l, w.law.H (w.scalar a l) ≤ d) :
    w.peak a ≤ d := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with e|e
  · exact e ▸ hd
  obtain ⟨l,_,rfl⟩ := mem_image.mp e
  exact h l

theorem gain_le (i : I) : w.gain a i ≤ (r i : ℝ) * w.peak a := by
  refine (sub_le_self _ (w.law.H_pos _)).trans ((w.law.H_joint _).trans ?_)
  calc
    _ ≤ ∑ _l : Fin (r i), w.peak a := by
      refine sum_le_sum fun l _ => ?_
      have he : (fun x => w.signal a i true x l) = w.scalar a ⟨i,l⟩ := by
        funext x
        simp [signal,scalar,observed,dot,forms,rows]
      rw [he]
      unfold peak
      apply le_max'
      exact mem_insert_of_mem (mem_image.mpr ⟨⟨i,l⟩,mem_univ _,rfl⟩)
    _ = _ := by simp

end Source

/-- The interference does not use the distinguished symbol. -/
theorem omit_self (a : Gains s r) {A : I → Type}
    (u : ∀ j, A j → Fin (s j) → ℝ) (i : I) (l : Fin (r i))
    (x y : ∀ j, A j) (h : ∀ j, j ≠ i → x j = y j) :
    dot (forms a (rows r i false l)) (fun j => u j.1 (x j.1) j.2) =
    dot (forms a (rows r i false l)) (fun j => u j.1 (y j.1) j.2) := by
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j.1 = i
  · simp [forms,rows,e]
  simp only [h _ e]

def direct (a : Gains s r) (i : I) (l : Fin (r i)) (v : Fin (s i) → ℝ) :=
  ∑ j : Fin (s i), a ⟨i,l⟩ ⟨i,j⟩ * v j

theorem add_self (a : Gains s r) (v : Ports s → ℝ) (i : I) (l : Fin (r i)) :
    dot (forms a (rows r i true l)) v =
    dot (forms a (rows r i false l)) v + direct a i l (fun j => v ⟨i,j⟩) := by
  rw [add_comm (dot (forms a (rows r i false l)) v), ← sub_eq_iff_eq_add, dot,dot, ← sum_sub_distrib, Fintype.sum_sigma,
    sum_eq_single i]
  · simp [forms,rows,direct]
  · intro j _ hj
    simp [forms,rows,hj]
  simp

namespace Source
variable (w : Source s) (a : Gains s r)

theorem gain_pos (i : I) : 0 ≤ w.gain a i := by
  let m := fun x : w.Space => x i
  have h : w.law.H (fun x => (m x,w.signal a i false x)) =
      w.law.H m + w.law.H (w.signal a i false) :=
    entropy_split w.prob i _ fun x y he => funext fun l => omit_self a w.send i l x y he
  have t := w.law.H_mono (f := fun x => (m x,w.signal a i false x))
    (g := fun x => (m x,w.signal a i true x)) (by
      intro x y e
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
      refine Prod.ext h₁ (funext fun l => ?_)
      have eq := congrFun h₂ l
      change x i = y i at h₁
      simp only [signal,observed, add_self,array,h₁] at eq
      exact add_right_cancel eq)
  unfold gain
  linarith only [h,t,w.law.H_pair m (w.signal a i true)]

theorem corner_bounds (i : I) : w.corner a i ∈ Set.Icc (0 : ℝ) (r i) := by
  refine ⟨div_nonneg (w.gain_pos a i) (w.peak_pos a),?_⟩
  rcases (w.peak_pos a).eq_or_lt with h|h
  · simp [corner,← h]
  exact (div_le_iff₀ h).mpr (w.gain_le a i)

theorem gain_eq (i : I) : w.gain a i = w.corner a i * w.peak a := by
  rcases (w.peak_pos a).eq_or_lt with h|h
  · rw [← h,mul_zero]
    simpa [← h] using (w.gain_le a i).antisymm (by rw [← h,mul_zero]; exact w.gain_pos a i)
  exact (div_mul_cancel₀ _ h.ne').symm

end Source

def boxes (a : Gains s r) : Set (I → ℝ) :=
  {x | x = 0 ∨ ∃ w : Source s, 0 < w.peak a ∧ ∀ i, x i ∈ Set.Icc 0 (w.corner a i)}

def region (a : Gains s r) := closure (boxes a)

theorem in_boxes (a : Gains s r) (w : Source s) {x : I → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 (w.corner a i)) : x ∈ boxes a := by
  rcases (w.peak_pos a).eq_or_lt with h|h
  · left
    ext i
    exact le_antisymm ((hx i).2.trans (by simp [Source.corner,← h])) (hx i).1
  exact Or.inr ⟨w,h,hx⟩

theorem compact_region (a : Gains s r) : IsCompact (region a) := by
  refine (isCompact_Icc (a := (0 : I → ℝ)) (b := fun i => (r i : ℝ))).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ isClosed_Icc)
  rintro x (h|⟨w,_,hx⟩)
  · subst x
    exact ⟨le_rfl,fun i => Nat.cast_nonneg _⟩
  exact ⟨fun i => (hx i).1,fun i => (hx i).2.trans (w.corner_bounds a i).2⟩

end Channel
end


/-! A direct decoder bound by pointwise Gaussian domination. -/
noncomputable section
namespace Channel
open Finset Real MeasureTheory ProbabilityTheory
open scoped Classical NNReal

variable {J M : Type} [Fintype J]

def density (v : ℝ≥0) (x y : J → ℝ) : ℝ := ∏ j, gaussianPDFReal (x j) v (y j)

theorem density_total {v : ℝ≥0} (hv : v ≠ 0) (x : J → ℝ) :
    ∫ y, density v x y = 1 := by
  unfold density
  rw [integral_fintype_prod_volume_eq_prod (fun i => gaussianPDFReal (x i) v)]
  simp [integral_gaussianPDFReal_eq_one _ hv]

theorem density_integrable {v : ℝ≥0} (hv : v ≠ 0) (x : J → ℝ) :
    Integrable (density v x) := by
  by_contra h
  exact one_ne_zero ((density_total hv x).symm.trans (integral_undef h))

theorem density_pos (v : ℝ≥0) (x y : J → ℝ) : 0 ≤ density v x y :=
  prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

def chance (v : ℝ≥0) (x : J → ℝ) (E : Set (J → ℝ)) := ∫ y in E, density v x y

theorem chance_nonneg (v : ℝ≥0) (x : J → ℝ) (E : Set (J → ℝ)) :
    0 ≤ chance v x E := integral_nonneg (density_pos v x)

theorem decoder_total [Fintype M] {v : ℝ≥0} (hv : v ≠ 0) (x : J → ℝ)
    (d : (J → ℝ) → M) (hd : ∀ m, MeasurableSet {y | d y = m}) :
    ∑ m, chance v x {y | d y = m} = 1 := by
  simp only [chance, ← integral_indicator (hd _)]
  rw [← integral_finsetSum _ (fun m _ => (density_integrable hv x).indicator (hd m))]
  simpa [Set.indicator] using density_total hv x

private theorem scalar_dom (x y : ℝ) :
    gaussianPDFReal x 1 y ≤ exp 2 * gaussianPDFReal ⌊x⌋ 2 y := by
  have h : (√(2 * π))⁻¹ ≤ exp 1 * (√(2 * π * 2))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    have ht : √(2 * π * 2) ≤ √(2 * π) * 2 := by
      rw [sqrt_mul (by positivity : 0 ≤ 2 * π)]
      exact mul_le_mul_of_nonneg_left (by norm_num [Real.sqrt_le_iff]) (sqrt_nonneg _)
    exact ht.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (1:ℝ)])
      (sqrt_nonneg _))
  have h' : exp (-(y-x)^2 / 2) ≤ exp 1 * exp (-(y-⌊x⌋)^2 / 4) := by
    rw [← exp_add, exp_le_exp]
    have hx : 0 ≤ x - ⌊x⌋ := sub_nonneg.mpr (Int.floor_le x)
    have hx' : x - ⌊x⌋ ≤ 1 := by linarith [Int.lt_floor_add_one x]
    nlinarith [sq_nonneg (y-x-(x-⌊x⌋)),mul_le_mul_of_nonneg_left hx' hx]
  unfold gaussianPDFReal
  norm_num only [NNReal.coe_one,NNReal.coe_ofNat,mul_one,show (2:ℝ)*2=4 by norm_num]
  refine (mul_le_mul h h' (by positivity) (by positivity)).trans_eq ?_
  rw [show exp 2 = exp 1 * exp 1 by rw [← exp_add]; norm_num]
  ring

theorem chance_dom (x : J → ℝ) (E : Set (J → ℝ)) :
    chance 1 x E ≤ exp (2 * Fintype.card J) * chance 2 (fun j => ⌊x j⌋) E := by
  unfold chance
  rw [← integral_const_mul]
  apply integral_mono (density_integrable (by norm_num) _).integrableOn
    ((density_integrable (by norm_num) _).integrableOn.const_mul _)
  intro y
  refine (prod_le_prod₀ (fun _ _ => gaussianPDFReal_nonneg _ _ _)
    (fun j _ => scalar_dom (x j) (y j))).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,← exp_natCast_mul,mul_comm _ (2:ℝ)]
  rfl

end Channel
end


noncomputable section
namespace Channel
open Real Finset MeasureTheory
open scoped Classical

variable {M J Ω : Type} [Fintype J] [Fintype Ω] [Fintype M] [Nonempty M]

def averageError (P : Law Ω) (m : Ω → M) (x : Ω → J → ℝ) (d : (J → ℝ) → M) :=
  ∑ w, P.w w * (1 - chance 1 (x w) {y | d y = m w})

/-- One bit for mixing the reference decoder with a uniform guess. -/
theorem decoder_bound (P : Law Ω) (m : Ω → M) (x : Ω → J → ℝ) (d : (J → ℝ) → M)
    (hd : ∀ a, MeasurableSet {y | d y = a}) :
    let g := fun w j => ⌊x w j⌋
    P.H (fun w => (g w,m w)) ≤ P.H g + (2 + 2 * Fintype.card J / log 2) +
      2 * averageError P m x d * Law.bits (Fintype.card M) := by
  intro g
  let N : ℝ := Fintype.card M
  have hn : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos (α := M)
  have hn' : 0 < N := by linarith
  let q (b : J → ℤ) (a : M) := chance 2 (fun j => b j) {y | d y = a}
  have hq (b a) : 0 ≤ q b a := chance_nonneg _ _ _
  let k (p : (J → ℤ) × M) := 2 / (q p.1 p.2 + N⁻¹)
  have hk (p) : 0 < k p := div_pos (by norm_num) (by have := hq p.1 p.2; positivity)
  have hb (b : J → ℤ) : ∃ t : Finset ((J → ℤ) × M), (∑ p ∈ t, (k p)⁻¹) ≤ 1 ∧
      ∀ w, g w = b → (g w,m w) ∈ t := by
    refine ⟨univ.image (Prod.mk b),?_,fun w hw => by rw [hw]; exact mem_image_of_mem _ (mem_univ _)⟩
    rw [sum_image (by intro a _ c _ h; exact (Prod.mk.inj h).2)]
    have ht : ∑ a, q b a = 1 := decoder_total (by norm_num) _ _ hd
    simp only [k, inv_div, ← sum_div, sum_add_distrib, ht, sum_const, card_univ, nsmul_eq_mul]
    change (1 + N * N⁻¹) / 2 ≤ _
    rw [mul_inv_cancel₀ hn'.ne']
    norm_num
  have he (w : Ω) : log (k (g w,m w)) ≤ (2 * log 2 + 2 * Fintype.card J) +
      2 * (1 - chance 1 (x w) {y | d y = m w}) * log N := by
    let c := chance 1 (x w) {y | d y = m w}
    let D : ℝ := 2 * Fintype.card J
    have ht : c ≤ 1 := by
      rw [← decoder_total (v := 1) (by norm_num) (x w) d hd]
      exact single_le_sum (f := fun a => chance 1 (x w) {y | d y = a})
        (fun a _ => chance_nonneg _ _ _) (mem_univ (m w))
    have hl := log_nonneg hn
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have hD : 0 ≤ D := by unfold D; positivity
    change _ ≤ 2 * log 2 + D + 2 * (1 - c) * log N
    by_cases hs : c ≤ 1/2
    · have h : k (g w,m w) ≤ 2 * N := by
        unfold k
        rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (hq _ _) (by positivity)),mul_assoc,
          mul_add,mul_inv_cancel₀ hn'.ne']
        linarith [mul_nonneg hn'.le (hq (g w) (m w))]
      have t := log_le_log (hk _) h
      rw [log_mul (by norm_num) hn'.ne'] at t
      nlinarith
    have h : k (g w,m w) ≤ (2*2) * exp D := by
      have hc : c ≤ exp D * q (g w) (m w) := chance_dom _ _
      unfold k
      rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (hq _ _) (by positivity))]
      linarith [mul_nonneg (exp_pos D).le (inv_pos.mpr hn').le]
    have t := log_le_log (hk _) h
    rw [log_mul (by norm_num) (exp_pos _).ne',log_mul (by norm_num) (by norm_num),log_exp] at t
    nlinarith
  have t := sum_le_sum (s := univ) (fun w _ => mul_le_mul_of_nonneg_left (he w) (P.nonneg w))
  have te : ∑ w, P.w w * log (k (g w,m w)) ≤
      2 * log 2 + 2 * Fintype.card J + 2 * averageError P m x d * log N := by
    refine t.trans_eq ?_
    simp only [mul_add,sum_add_distrib,← sum_mul,P.total,one_mul,averageError]
    simp only [mul_sum,sum_mul]
    congr 1
    exact sum_congr rfl fun w _ => by ring
  refine (P.H_kraft hk hb).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  refine (div_le_div_of_nonneg_right te (log_pos (by norm_num : (1:ℝ) < 2)).le).trans_eq ?_
  rw [add_div,add_div,mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne',
    mul_div_assoc _ (log N)]
  rfl

end Channel

#print axioms Channel.decoder_bound
end


noncomputable section
namespace Channel
open Finset Real MeasureTheory
open scoped Classical

def equiprob (M : Type) [Fintype M] [Nonempty M] : Law M where
  w _ := (Fintype.card M : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

variable {I : Type} [Fintype I] {s r : I → ℕ}

/-- Deterministic encoders. The encoder sees only its own message. -/
structure Block (s r : I → ℕ) where
  n : ℕ
  pos : 0 < n
  size : I → ℕ
  active : ∀ i, 0 < size i
  enc : ∀ i, Fin (size i) → Fin n → Fin (s i) → ℝ
  dec : ∀ i, (Fin (r i) × Fin n → ℝ) → Fin (size i)
  borel : ∀ i m, MeasurableSet {y | dec i y = m}

namespace Block
variable (c : Block s r)
abbrev Msg (i : I) := Fin (c.size i)
instance msgNonempty (i : I) : Nonempty (c.Msg i) := ⟨⟨0,c.active i⟩⟩
abbrev All := ∀ i, c.Msg i
def prob := productLaw (fun i => equiprob (c.Msg i))
def values (x : c.All) (t : Fin c.n) (j : Ports s) := c.enc j.1 (x j.1) t j.2
def energy (i : I) := ∑ x, c.prob.w x * ∑ t, ∑ j, (c.enc i (x i) t j)^2
def rate (i : I) := Law.bits (c.size i) / c.n

variable (a : Gains s r)
def wave (i : I) (x : c.All) (p : Fin (r i) × Fin c.n) :=
  dot (forms a (rows r i true p.1)) (c.values x p.2)
def err (i : I) := averageError c.prob (fun x => x i) (c.wave a i) (c.dec i)
def gridAt (i : I) (b : Bool) := rawGrid (forms a) c.values (rows r i b)

theorem message (i : I) : c.prob.H (fun x => x i) = Law.bits (c.size i) := by
  have hm (x : c.All) : c.prob.mass (fun y => y i) (x i) = (c.size i : ℝ)⁻¹ := by
    have h := productLaw_marginal (fun j => equiprob (c.Msg j)) i
      (fun a => if a = x i then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,← sum_filter] at h
    unfold Law.mass prob
    convert h.trans (show _ = (c.size i : ℝ)⁻¹ by rw [sum_filter,sum_ite_eq']; simp [equiprob,Msg]) using 2
    congr 1
  simp only [Law.H,hm,← sum_mul,c.prob.total,one_mul,log_inv,neg_neg,Law.bits]

theorem scaled {P : ℝ} {k : ℕ} (h : ∀ i, c.energy i ≤ c.n * P)
    (hk : P ≤ ((2:ℝ)^k)^2) :
    power c.prob k c.values ≤ (Fintype.card I : ℝ) * c.n := by
  have hsum : (∑ x, c.prob.w x * ∑ p : Fin c.n × Ports s, (c.values x p.1 p.2)^2) =
      ∑ i, c.energy i := by
    unfold energy
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_sigma,values]
    rw [sum_comm]
  simp only [power,div_pow,← sum_div,← mul_div_assoc]
  rw [hsum,div_le_iff₀ (by positivity)]
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

/-- Knowing the wanted message and total bin leaves one carry per row and use. -/
theorem carry (i : I) :
    Law.bits (c.size i) + c.prob.H (c.gridAt a i false) ≤
    c.prob.H (fun x => (c.gridAt a i true x,x i)) + (r i : ℝ) * c.n := by
  let J := Fin (r i) × Fin c.n
  let f (x : c.All) := (x i,c.gridAt a i false x)
  let g (x : c.All) := (c.gridAt a i true x,x i)
  have he : c.prob.H f = Law.bits (c.size i) + c.prob.H (c.gridAt a i false) := by
    rw [← c.message i]
    apply entropy_split (fun j => equiprob (c.Msg j))
    intro x y h
    funext p
    exact congrArg Int.floor (omit_self a (fun j m => c.enc j m p.2) i p.1 x y h)
  let q (p : J) (x : c.All) := c.gridAt a i false x p
  have h (p : J) : Choices 2 (q p) g := by
    rintro ⟨b,m⟩
    let v := direct a i p.1 (c.enc i m p.2)
    refine ⟨{b p - ⌊v⌋, b p - ⌊v⌋ - 1},card_le_two,?_⟩
    intro x hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
    let u := dot (forms a (rows r i false p.1)) (c.values x p.2)
    have lo : ⌊u⌋ + ⌊v⌋ ≤ ⌊u+v⌋ := by
      apply Int.le_floor.mpr
      rw [Int.cast_add]
      exact add_le_add (Int.floor_le _) (Int.floor_le _)
    have hi : ⌊u+v⌋ < ⌊u⌋ + ⌊v⌋ + 2 := by
      apply Int.floor_lt.mpr
      push_cast
      linarith [Int.lt_floor_add_one u,Int.lt_floor_add_one v]
    simp only [mem_insert,mem_singleton,q,gridAt,rawGrid,binOf,add_self]
    change ⌊u⌋ = ⌊u+v⌋ - ⌊v⌋ ∨ ⌊u⌋ = ⌊u+v⌋ - ⌊v⌋ - 1
    omega
  have hc := Choices.family (k := fun _ => 2) h
  rw [prod_const, card_univ] at hc
  have hb : Choices (2 ^ Fintype.card J) f g := by
    intro b
    obtain ⟨t,ht,hm⟩ := hc b
    refine ⟨t.image (Prod.mk b.2),card_image_le.trans ht,?_⟩
    intro x hx
    exact mem_image.mpr ⟨_,hm x hx, Prod.ext (congrArg Prod.snd hx).symm rfl⟩
  rw [← he]
  refine (c.prob.H_le (by positivity) hb).trans_eq ?_
  simp only [Law.bits,J,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,log_pow,mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne',
    Nat.cast_mul,g]

theorem grid_rate (i : I) :
    (c.n : ℝ) * ((1 - 2 * c.err a i) * c.rate i) ≤
      c.prob.H (c.gridAt a i true) - c.prob.H (c.gridAt a i false) +
      c.n * (2 + (r i : ℝ) * (1 + 2 / log 2)) := by
  have h := decoder_bound c.prob (fun x => x i) (c.wave a i) (c.dec i) (c.borel i)
  change c.prob.H (fun x => (c.gridAt a i true x,x i)) ≤ c.prob.H (c.gridAt a i true) +
    (2 + 2 * Fintype.card (Fin (r i) × Fin c.n) / log 2) +
      2 * c.err a i * Law.bits (Fintype.card (Fin (c.size i))) at h
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
  have hn : (1:ℝ) ≤ c.n := by exact_mod_cast c.pos
  rw [rate,mul_left_comm,mul_div_cancel₀ _ (by linarith : (c.n:ℝ) ≠ 0)]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h,c.carry a i,hn]

end Block

def capacity (a : Gains s r) (P : ℝ) : Set (I → ℝ) :=
  {R | (∀ i, 0 ≤ R i) ∧ ∀ η : ℝ, 0 < η → ∀ L : ℕ, ∃ c : Block s r, L ≤ c.n ∧
    ∀ i, c.energy i ≤ c.n * P ∧ c.err a i ≤ η ∧ R i ≤ c.rate i + η}

def scale (P : ℝ) := log P / (2 * log 2)

def normalized (a : Gains s r) (P : ℝ) : Set (I → ℝ) :=
  (fun R i => R i / scale P) '' capacity a P

end Channel

#print axioms Channel.Block.grid_rate
end


noncomputable section
namespace Channel
open Real Finset Filter
open scoped Classical Topology

variable {I : Type} [Fintype I] {s r : I → ℕ}

theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_log_atTop.atTop_div_const (by positivity)

theorem dyadic {P : ℝ} (hp : 0 < P) : P ≤ ((2:ℝ)^⌈scale P⌉₊)^2 := by
  apply (log_le_log_iff hp (by positivity)).mp
  rw [log_pow,log_pow]
  have h := (div_le_iff₀ (show 0 < 2 * log 2 by positivity)).mp (Nat.le_ceil (scale P))
  push_cast
  linarith

private theorem bits_pos {k : ℕ} (h : 0 < k) : 0 ≤ Law.bits k :=
  div_nonneg (log_nonneg (by exact_mod_cast h : (1:ℝ) ≤ k)) (by positivity)

def overhead (p m C U d : ℕ) :=
  (d : ℝ) * Law.bits U + (d * Law.bits C + 2 * (m + 4 * (p : ℝ) + d)) +
    (2 + (d : ℝ) * (1 + 2 / log 2))

/-- The finite outer estimate with constants independent of all message sets and block lengths. -/
theorem finite_outer (a : Gains s r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C U n₀ : ℕ, ∀ n ≥ n₀, ∀ (P : ℝ), P ≤ ((2:ℝ)^n)^2 →
      ∀ c : Block s r, (∀ i, c.energy i ≤ c.n * P) →
      ∃ w : Source s, ∀ i, (1 - 2 * c.err a i) * c.rate i ≤
        (n : ℝ) * w.corner a i + 2 * r i * δ * n +
        overhead (Fintype.card (Ports s)) (Fintype.card I) C U (r i) := by
  obtain ⟨C,n₀,U,_,hu,h⟩ := power_comparison (forms a) hδ
  refine ⟨C,U,n₀,?_⟩
  intro n hn P hp c hc
  obtain ⟨f,_,_,_,_,hpack⟩ := h n hn
  obtain ⟨t,ht⟩ := hpack c.All (Fin c.n) c.values
  have hpow : power c.prob n c.values ≤ (Fintype.card I : ℝ) * Fintype.card (Fin c.n) := by
    rw [Fintype.card_fin]
    exact c.scaled hc hp
  obtain ⟨hd,hs⟩ := ht c.prob _ hpow
  let w : Source s := {
    alphabet := c.Msg
    prob := fun i => equiprob (c.Msg i)
    send := fun i m j => dot t (fun l => f (remainder n (c.enc i m l j))) }
  have hpeak : w.peak a ≤ c.n * ((n:ℝ) + Law.bits U + δ*n) := by
    have hu' := bits_pos hu
    refine w.peak_le a (by positivity) ?_
    intro l
    have hl := hs (l,true)
    rw [Fintype.card_fin] at hl
    have ha : forms a (l,true) = a l := by ext; simp [forms]
    rw [ha] at hl
    exact hl
  refine ⟨w,?_⟩
  intro i
  have hg := hd (Fin (r i)) (rows r i true) (rows r i false)
  simp only [Fintype.card_fin] at hg
  change c.prob.H (c.gridAt a i true) - c.prob.H (c.gridAt a i false) ≤
    w.gain a i + c.n * ((r i : ℝ) * (Law.bits C + δ*n) +
      2 * (Fintype.card I + 4 * (Fintype.card (Ports s) : ℝ) + r i)) at hg
  rw [w.gain_eq] at hg
  have h1 := mul_le_mul_of_nonneg_left hpeak (w.corner_bounds a i).1
  have hu' := bits_pos hu
  have h2 := mul_le_mul_of_nonneg_right (w.corner_bounds a i).2
    (show 0 ≤ (c.n : ℝ) * (Law.bits U + δ*n) by positivity)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr c.pos : (0:ℝ) < c.n)
  unfold overhead
  linarith only [h1,h2,hg,c.grid_rate a i]

private theorem reliable {a : Gains s r} {P : ℝ} {R : I → ℝ} (hR : R ∈ capacity a P) :
    ∃ c : Block s r, (∀ i, c.energy i ≤ c.n * P) ∧
      ∀ i, R i ≤ (1 - 2 * c.err a i) * c.rate i + 1 := by
  obtain ⟨M,hM⟩ := uniform_nat R
  let η := 1 / (2 + 2*(M:ℝ))
  have he : 0 < η := by unfold η; positivity
  have heq : η * (2 + 2*(M:ℝ)) = 1 := one_div_mul_cancel (by positivity)
  have ht : 0 ≤ 1 - 2 * η := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨c,_,hc⟩ := hR.2 η he 1
  refine ⟨c,fun i => (hc i).1,fun i => ?_⟩
  obtain ⟨_,herr,hr⟩ := hc i
  have hr' : 0 ≤ c.rate i := div_nonneg (bits_pos (c.active i)) (Nat.cast_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left (hM i) he.le
  have h₂ := mul_le_mul_of_nonneg_left hr ht
  have h₃ := mul_le_mul_of_nonneg_right herr hr'
  linarith [sq_nonneg η]

theorem operational_outer (a : Gains s r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P in atTop, ∀ x ∈ normalized a P, ∃ y ∈ boxes a, dist x y ≤ ε := by
  obtain ⟨M,hM⟩ := uniform_nat (fun i => (r i : ℝ))
  let δ := ε / (4 * ((M:ℝ) + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' (i : I) : 2 * (r i : ℝ) * δ ≤ ε / 2 := by
    have ht : δ * (4 * ((M:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right (hM i) hδ.le]
  obtain ⟨C,U,n₀,h⟩ := finite_outer a hδ
  let b (i : I) := overhead (Fintype.card (Ports s)) (Fintype.card I) C U (r i)
  have hlarge : ∀ᶠ P in atTop, ∀ i, r i + ε/2 + b i + 1 ≤ ε/2 * scale P := by
    apply eventually_all.mpr
    intro i
    filter_upwards [scale_top.eventually (eventually_ge_atTop
      (((r i:ℝ) + ε/2 + b i + 1)/(ε/2)))] with P hp
    exact (div_le_iff₀' (by positivity)).mp hp
  filter_upwards [hlarge,scale_top.eventually (eventually_ge_atTop (n₀:ℝ)),
    scale_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with P hb hn hs hp
  rintro _ ⟨R,hR,rfl⟩
  obtain ⟨c,hc,hr⟩ := reliable hR
  let n := ⌈scale P⌉₊
  have hn' : n₀ ≤ n := by exact_mod_cast hn.trans (Nat.le_ceil _)
  obtain ⟨w,hw⟩ := h n hn' P (dyadic hp) c hc
  let y := fun i => min (R i / scale P) (w.corner a i)
  refine ⟨y,in_boxes a w (fun i => ⟨le_min (div_nonneg (hR.1 i) hs.le)
    (w.corner_bounds a i).1,min_le_right _ _⟩),?_⟩
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hε.le).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), sub_le_iff_le_add']
  change R i / scale P ≤ min _ _ + ε
  rw [← min_add_add_right]
  refine le_min (by linarith) ((div_le_iff₀ hs).mpr ?_)
  have hu : (n:ℝ) ≤ scale P + 1 := (Nat.ceil_lt_add_one hs.le).le
  have h₁ := mul_le_mul_of_nonneg_right hu (w.corner_bounds a i).1
  have h₂ := mul_le_mul_of_nonneg_right (hδ' i) (Nat.cast_nonneg (α := ℝ) n)
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ ε/2 by positivity)
  have hi := hb i
  unfold b at hi
  linarith only [hr i,hw i,h₁,h₂,h₃,hi,(w.corner_bounds a i).2]

end Channel

#print axioms Channel.finite_outer
#print axioms Channel.operational_outer
end


#print axioms Channel.compact_region
