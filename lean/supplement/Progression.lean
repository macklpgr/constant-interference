import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! Small growth for rational spans of monomials, allowing arbitrary relations. -/
noncomputable section
namespace Channel
open Module Finset Filter
open scoped Classical

variable {D : Type} [Fintype D] (a : D → ℝ)

def monomial (n : ℕ) (e : D → Fin (n+1)) := ∏ i, a i ^ (e i).val

def layer (n : ℕ) := Submodule.span ℚ (Set.range (monomial a n))

instance layerFinite (n : ℕ) : FiniteDimensional ℚ (layer a n) :=
  Module.Finite.span_of_finite ℚ (Set.finite_range _)

theorem layer_le (n : ℕ) : layer a n ≤ layer a (n+1) := by
  apply Submodule.span_mono
  rintro _ ⟨e, rfl⟩
  exact ⟨fun i => (e i).castSucc, rfl⟩

theorem layer_mul (n : ℕ) (j : D) (x : ℝ) (hx : x ∈ layer a n) :
    a j * x ∈ layer a (n+1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨fun i => if i = j then (e i).succ else (e i).castSucc, ?_⟩
    unfold monomial
    rw [← show (∏ i : D, if i = j then a i else 1) = a j by simp, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : i = j
    · simp [h, pow_succ']
    · simp [h]
  | zero => simp
  | add x y _ _ h k => rw [mul_add]; exact add_mem h k
  | smul c x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem layer_pos (n : ℕ) : 0 < finrank ℚ (layer a n) := by
  have one : (1 : ℝ) ∈ layer a n :=
    Submodule.subset_span ⟨fun _ => 0, by simp [monomial]⟩
  exact finrank_pos_iff.mpr ⟨⟨⟨1, one⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩

theorem layer_bound (n : ℕ) : finrank ℚ (layer a n) ≤ (n+1) ^ Fintype.card D := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using!
    (finrank_range_le_card (R := ℚ) (monomial a n))

/-- If every two steps expanded by a fixed factor, the even layers would
eventually exceed the number of monomials in the defining box. -/
theorem slow_growth {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, (finrank ℚ (layer a (n+2)) : ℝ) ≤
      (1 + δ) * (finrank ℚ (layer a n) : ℝ) := by
  let d := Fintype.card D
  have hr : 1 < 1 + δ := by linarith
  by_contra! h
  have lower (k : ℕ) : (1 + δ)^k ≤ (finrank ℚ (layer a (2*k)) : ℝ) := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact_mod_cast layer_pos a (2*0)
    | succ k ih =>
      rw [mul_add, mul_one, pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (h (2*k)).le
  obtain ⟨k, hk, hp⟩ := ((tendsto_pow_const_div_const_pow_of_one_lt d hr).eventually
    (gt_mem_nhds (show (0 : ℝ) < (3^d : ℝ)⁻¹ by positivity)) |>.and
    (eventually_ge_atTop 1)).exists
  have hu : (finrank ℚ (layer a (2*k)) : ℝ) ≤ (3*(k : ℝ))^d := by
    exact_mod_cast (layer_bound a (2*k)).trans (Nat.pow_le_pow_left (show 2*k+1 ≤ 3*k by omega) d)
  rw [mul_pow] at hu
  have e := (div_lt_iff₀ (show (0 : ℝ) < (1+δ)^k by positivity)).mp hk
  rw [inv_mul_eq_div, lt_div_iff₀ (by positivity), mul_comm] at e
  exact (not_lt_of_ge ((lower k).trans hu)) e

end Channel

#print axioms Channel.slow_growth
