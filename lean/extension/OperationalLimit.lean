import Finish
import Fano
import FiniteCoding

noncomputable section
open scoped Topology
open Filter
namespace Channel

variable {I : Type} [Fintype I] {s r : I → ℕ}

lemma finite_decoding : DiscreteFano s :=
  fun w => discrete_fano w

theorem achieve (a : Gains s r) : SparseCodes a :=
  sparse_from_finite a finite_coding finite_decoding

/-- The two directed approximations, stated with explicit witnesses. -/
theorem both_directions (a : Gains s r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P in atTop, (∀ x ∈ normalized a P, ∃ y ∈ region a, dist x y ≤ ε) ∧
      (∀ y ∈ region a, ∃ x ∈ normalized a P, dist y x ≤ ε) := by
  filter_upwards [operational_outer a hε,operational_inner (achieve a) hε] with P ho hi
  refine ⟨fun x hx => ?_,hi⟩
  obtain ⟨y,hy,d⟩ := ho x hx
  exact ⟨y,subset_closure hy,d⟩

/-- Theorem 1 for arbitrary constant real gains. -/
theorem degrees_of_freedom (a : Gains s r) :
    Tendsto (fun P => Metric.hausdorffDist (normalized a P) (region a)) atTop (𝓝 0) :=
  hausdorff (achieve a)

theorem closed_normalized (a : Gains s r) {P : ℝ} (h : 0 < scale P) :
    IsClosed (normalized a P) := by
  have eq : normalized a P = (fun x i => x i * scale P) ⁻¹' capacity a P := by
    ext x
    constructor
    · rintro ⟨R,hR,rfl⟩
      simpa [Set.mem_preimage,div_mul_cancel₀ _ h.ne'] using hR
    · intro hx
      exact ⟨_,hx,funext fun i => mul_div_cancel_right₀ _ h.ne'⟩
  rw [eq]
  exact (closed_capacity _ _).preimage (by fun_prop)

theorem compact_normalized (a : Gains s r) :
    ∀ᶠ P in atTop, (normalized a P).Nonempty ∧ IsCompact (normalized a P) := by
  filter_upwards [operational_outer a (show (0:ℝ) < 1 by norm_num),
    scale_top.eventually (eventually_gt_atTop 0),eventually_ge_atTop 0] with P ho hs hp
  refine ⟨Set.Nonempty.image _ ⟨0,zero_capacity a hp⟩,?_⟩
  refine (isCompact_Icc (a := (0 : I → ℝ)) (b := fun i => (r i : ℝ)+1)).of_isClosed_subset
    (closed_normalized a hs) ?_
  rintro x hx
  obtain ⟨y,hy,hd⟩ := ho x hx
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by norm_num)] at hd
  constructor
  · obtain ⟨R,hR,rfl⟩ := hx
    exact fun i => div_nonneg (hR.1 i) hs.le
  intro i
  have hb : y i ≤ (r i : ℝ) := by
    rcases hy with rfl|⟨w,_,hw⟩
    · exact Nat.cast_nonneg _
    exact (hw i).2.trans (w.corner_bounds a i).2
  have ht := hd i
  rw [Pi.sub_apply,Real.norm_eq_abs] at ht
  change x i ≤ (r i : ℝ) + 1
  linarith [(abs_le.mp ht).2]

#print axioms compact_normalized
#print axioms finite_decoding
#print axioms achieve
#print axioms both_directions
#print axioms degrees_of_freedom

end Channel
