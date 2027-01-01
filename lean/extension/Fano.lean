import Book

/-!
Section 5. A conditional reference distribution for finite laws proves
the required one-bit Fano bound without assumptions on the decoding
channel or on its dependence on the input.
-/
noncomputable section
namespace Channel
open Real Finset
open scoped Classical

namespace Law
variable {Ω X U : Type} [Fintype Ω] [Fintype X] [Fintype U] (P : Law Ω)

private theorem mass_nn {A : Type} (f : Ω → A) (a : A) : 0 ≤ P.mass f a :=
  sum_nonneg fun i _ => P.nonneg i

private theorem sum_mass (u : Ω → U) : ∑ a, P.mass u a = 1 := by
  simp only [mass, sum_filter]
  rw [sum_comm]
  simp [P.total]

omit [Fintype U] in
private theorem mass_drop (x : Ω → X) (u : Ω → U) (b : U) :
    ∑ a, P.mass (fun z => (x z,u z)) (a,b) = P.mass u b := by
  simp only [mass, sum_filter, Prod.mk.injEq]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : u z = b <;> simp [e]

private def guess (y b : U) : ℝ :=
  if y = b then 1/2 else (Fintype.card U : ℝ)⁻¹ / 2

private theorem guess_pos (y b : U) : 0 < guess y b := by
  have : Nonempty U := ⟨y⟩
  unfold guess
  split <;> positivity

private theorem sum_guess (y : U) : ∑ b, guess y b ≤ 1 := by
  have : Nonempty U := ⟨y⟩
  have h : 0 < (Fintype.card U : ℝ) := by positivity
  refine (sum_le_sum (s := univ) (f := guess y)
    (g := fun b => (if y = b then (1:ℝ)/2 else 0) + (Fintype.card U : ℝ)⁻¹ / 2)
    ?_).trans ?_
  · intro b _
    unfold guess
    split <;> linarith [inv_pos.mpr h]
  · rw [sum_add_distrib, sum_ite_eq, sum_const, card_univ, nsmul_eq_mul,
      ← mul_div_assoc, mul_inv_cancel₀ h.ne']
    norm_num

private def reference (x : Ω → X) (u y : Ω → U) (p : U × U × X) :=
  P.mass y p.1 * guess p.1 p.2.1 *
    (P.mass (fun z => (x z,u z)) (p.2.2,p.2.1) / P.mass u p.2.1)

omit [Fintype X] in
private theorem ref_nn (x : Ω → X) (u y : Ω → U) (p : U × U × X) :
    0 ≤ P.reference x u y p :=
  mul_nonneg (mul_nonneg (P.mass_nn _ _) (guess_pos _ _).le)
    (div_nonneg (P.mass_nn _ _) (P.mass_nn _ _))

private theorem ref_total (x : Ω → X) (u y : Ω → U) :
    ∑ p, P.reference x u y p ≤ 1 := by
  rw [← P.sum_mass y, Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_of_le_one_right (P.mass_nn y a) (sum_guess a))
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  simp only [reference, ← mul_sum, ← sum_div, P.mass_drop]
  by_cases h : P.mass u b = 0
  · rw [h,div_zero,mul_zero]
    exact mul_nonneg (P.mass_nn _ _) (guess_pos _ _).le
  · rw [div_self h,mul_one]

omit [Fintype X] in
private theorem ref_pos (x : Ω → X) (u y : Ω → U) (z : Ω) (hz : 0 < P.w z) :
    0 < P.reference x u y (y z,u z,x z) :=
  mul_pos (mul_pos (hz.trans_le (P.mass_ge y z)) (guess_pos _ _))
    (div_pos (hz.trans_le (P.mass_ge (fun w => (x w,u w)) z))
      (hz.trans_le (P.mass_ge u z)))

omit [Fintype X] in
private theorem ref_cost (x : Ω → X) (u y : Ω → U) (z : Ω) :
    P.w z * log (P.reference x u y (y z,u z,x z)) =
    P.w z * log (P.mass y (y z)) +
    P.w z * log (P.mass (fun w => (x w,u w)) (x z,u z)) -
    P.w z * log (P.mass u (u z)) - P.w z * log 2 -
    (if y z = u z then 0 else P.w z) * log (Fintype.card U) := by
  rcases (P.nonneg z).eq_or_lt with e|e
  · simp [← e]
  have hu := e.trans_le (P.mass_ge u z)
  have hy := e.trans_le (P.mass_ge y z)
  have hx := e.trans_le (P.mass_ge (fun w => (x w,u w)) z)
  have hg := guess_pos (y z) (u z)
  have : Nonempty U := ⟨y z⟩
  have hn : 0 < (Fintype.card U : ℝ) := by positivity
  unfold reference
  rw [log_mul (mul_pos hy hg).ne' (div_pos hx hu).ne', log_mul hy.ne' hg.ne',
    log_div hx.ne' hu.ne']
  unfold guess
  split
  · rw [log_div one_ne_zero (by norm_num), log_one]; ring
  · rw [log_div (inv_pos.mpr hn).ne' (by norm_num), log_inv]; ring

theorem fano_pair (x : Ω → X) (u y : Ω → U) :
    P.H (fun z => (x z,y z)) + P.H u ≤
      P.H (fun z => (x z,u z)) + P.H y + 1 +
      (∑ z, if y z = u z then 0 else P.w z) * bits (Fintype.card U) := by
  let f : Ω → U × U × X := fun z => (y z,u z,x z)
  have hsub : ∑ p ∈ univ.image f, P.reference x u y p ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => P.ref_nn x u y p)).trans
      (P.ref_total x u y)
  have h := P.cross f (P.reference x u y) (P.ref_nn x u y)
    (by convert hsub using 2; congr 1; exact Subsingleton.elim _ _) (P.ref_pos x u y)
  have hm : P.H (fun z => (x z,y z)) ≤ P.H f := P.H_mono (fun v w eq =>
    Prod.ext (congrArg (fun p : U × U × X => p.2.2) eq) (congrArg Prod.fst eq))
  refine (add_le_add (hm.trans h) le_rfl).trans ?_
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  simp only [f, P.ref_cost, sum_sub_distrib, sum_add_distrib, ← sum_mul, P.total, one_mul,
    H,bits]
  field_simp
  linarith

end Law


variable {I : Type} [Fintype I] {s : I → ℕ} (w : Source s)

theorem joint_marginal_H {A : Type} (V : w.Space → Law w.Space) (f : w.Space → A) :
    (joint w V).H (fun z => f z.1) = w.law.H f := by
  have hm (a : A) : (joint w V).mass (fun z => f z.1) a = w.law.mass f a := by
    simp only [Law.mass, sum_filter, Fintype.sum_prod_type, joint]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : f x = a <;> simp [h, ← mul_sum, Law.total]
  unfold Law.H
  simp only [hm,Fintype.sum_prod_type]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  simp only [joint, ← sum_mul, ← mul_sum, Law.total, mul_one]

theorem joint_mismatch (V : w.Space → Law w.Space) (u : w.Space → w.Space) :
    (∑ z : w.Space × w.Space, @ite ℝ (z.2 = u z.1) (Classical.propDecidable _) 0 ((joint w V).w z)) =
      ∑ x, w.law.w x * (1 - (V x).w (u x)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have eq (b : w.Space) :
      (@ite ℝ (b = u x) (Classical.propDecidable _) 0 ((joint w V).w (x,b))) =
        w.law.w x * ((V x).w b - (if b = u x then (V x).w b else 0)) := by
    by_cases h : b = u x <;> simp [h, joint]
  simp only [eq, ← mul_sum, sum_sub_distrib, Law.total, sum_ite_eq', mem_univ, ↓reduceIte]

/-- One-bit decoding penalty for recovering an arbitrary token from a
single user's finite observation. The output alphabet may include all
input tuples even when the token takes fewer distinct values. -/
theorem discrete_fano (W : ∀ _i : I, w.Space → Law w.Space) (i : I) (u : w.Space → w.Space) :
    w.law.H (fun x => x i) + w.law.H u - w.law.H (fun x => (x i,u x)) ≤
      info w W i + 1 + (∑ x, w.law.w x * (1 - (W i x).w (u x))) * Law.bits (Fintype.card w.Space) := by
  have h := (joint w (W i)).fano_pair (fun z => z.1 i) (fun z => u z.1) Prod.snd
  rw [joint_marginal_H w (W i) u, joint_marginal_H w (W i) (fun x => (x i,u x)),
    joint_mismatch w (W i) u] at h
  dsimp only [info]
  rw [joint_marginal_H w (W i) (fun x => x i)]
  linarith only [h]

#print axioms Law.fano_pair
#print axioms discrete_fano
end Channel
