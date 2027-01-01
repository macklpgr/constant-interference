import Encoding

/-! Removing the cube restriction on finite probability spaces. -/
noncomputable section
namespace Channel
open Real Finset
open scoped Classical

private theorem half_kraft (s : Finset ℤ) (hs : Set.InjOn Int.natAbs s) :
    ∑ z ∈ s, ((2 : ℝ)^(z.natAbs + 2))⁻¹ ≤ 1/2 := by
  have ht := summable_geometric_of_lt_one (show (0:ℝ) ≤ 2⁻¹ by norm_num)
    (by norm_num : (2:ℝ)⁻¹ < 1)
  have he := ht.sum_le_tsum (s.image Int.natAbs) (fun i _ => by positivity)
  rw [sum_image hs, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at he
  simp only [pow_add, mul_inv, ← inv_pow, ← sum_mul]
  linarith

private theorem int_kraft (s : Finset ℤ) :
    ∑ z ∈ s, ((2 : ℝ)^(z.natAbs + 2))⁻¹ ≤ 1 := by
  rw [← sum_filter_add_sum_filter_not s (fun z => 0 ≤ z)]
  refine le_trans (add_le_add (half_kraft _ ?_) (half_kraft _ ?_)) (by norm_num)
  all_goals
    intro x hx y hy h
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega

variable {Ω B I : Type} [Fintype Ω] [Fintype I]

/-- Side information consisting of an integer vector can be charged by
two bits plus the absolute value of each entry. No independence is needed. -/
theorem Law.H_integers (P : Law Ω) (g : Ω → B) (q : Ω → I → ℤ) :
    P.H (fun x => (g x,q x)) ≤ P.H g +
      ∑ x, P.w x * ∑ i, (|(q x i : ℝ)| + 2) := by
  let k := fun p : B × (I → ℤ) => ∏ i, (2 : ℝ)^((p.2 i).natAbs + 2)
  have hk (p) : 0 < k p := prod_pos fun _ _ => by positivity
  let s := fun i => univ.image fun x => q x i
  have hb (b : B) : ∃ t : Finset (B × (I → ℤ)), (∑ a ∈ t, (k a)⁻¹) ≤ 1 ∧
      ∀ x, g x = b → (g x,q x) ∈ t := by
    refine ⟨(Fintype.piFinset s).image (Prod.mk b),?_,fun x hx => ?_⟩
    · refine (sum_image_le_of_nonneg (fun a _ => (inv_pos.mpr (hk a)).le)).trans ?_
      simp only [k, ← prod_inv_distrib]
      rw [← prod_univ_sum s (fun _ z => ((2 : ℝ)^(z.natAbs + 2))⁻¹)]
      exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => by positivity)
        (fun i _ => int_kraft _)
    · rw [hx]
      exact mem_image_of_mem _ (Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ (mem_univ x))
  have he (x : Ω) : log (k (g x,q x)) = (∑ i, (|(q x i : ℝ)| + 2)) * log 2 := by
    rw [show k (g x,q x) = ∏ i, (2 : ℝ)^((q x i).natAbs + 2) from rfl,
      log_prod (fun _ _ => by positivity), sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have e : ((q x i).natAbs : ℝ) = |(q x i : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [log_pow, Nat.cast_add, e, Nat.cast_ofNat]
  have h := P.H_kraft hk (f := fun x => (g x,q x)) (g := g) hb
  simp only [he, ← mul_assoc, ← sum_mul, mul_div_cancel_right₀ _
    (log_pos (by norm_num : (1:ℝ) < 2)).ne'] at h
  exact h

/-- Uniformly for either sign of the input. -/
private theorem quotient_cost (x : ℝ) : |(⌊x⌋ : ℝ)| + 2 ≤ x^2 + 4 := by
  have h : |(⌊x⌋ : ℝ)| ≤ x^2 + 2 := by
    rw [abs_le]
    constructor <;> nlinarith [Int.floor_le x, Int.lt_floor_add_one x,
      sq_nonneg (x-1), sq_nonneg (x+1)]
  linarith

/-- An arbitrary observation can be augmented by all the quotients. The
charge is linear in dimension plus the total normalized second moment. -/
theorem Law.H_quotients (P : Law Ω) (g : Ω → B) (x : Ω → I → ℝ) (A : ℝ)
    (hp : ∑ w, P.w w * ∑ i, (x w i)^2 ≤ A) :
    P.H (fun w => (g w, fun i => ⌊x w i⌋)) ≤ P.H g + (A + 4 * Fintype.card I) := by
  refine (P.H_integers g (fun w i => ⌊x w i⌋)).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ w, P.w w * ∑ i, ((x w i)^2 + 4) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => quotient_cost _) (P.nonneg w)
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add,
        ← sum_mul, P.total, one_mul]
      linarith

end Channel

#print axioms Channel.Law.H_kraft
#print axioms Channel.Law.H_quotients
