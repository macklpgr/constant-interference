import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed

/-! A replacement for the trace pairing when the coefficient field has
infinite degree. We only need perfection on a prescribed finite subspace. -/
noncomputable section
namespace Channel
open Module
open scoped Classical

abbrev Space := Submodule ℚ ℝ
abbrev Functional := Dual ℚ ℝ

def paired (W U : Space) (l : Functional) : W →ₗ[ℚ] Dual ℚ U where
  toFun x := (l.comp (LinearMap.mul ℚ ℝ (x : ℝ))).comp U.subtype
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

@[simp] theorem paired_apply {W U : Space} (l : Functional) (x : W) (y : U) :
    paired W U l x y = l ((x : ℝ) * y) := rfl

def Perfect (W : Space) (l : Functional) : Prop :=
  ∀ x ∈ W, (∀ y ∈ W, l (x * y) = 0) → x = 0

theorem Perfect.bijective {W : Space} [FiniteDimensional ℚ W] {l : Functional}
    (h : Perfect W l) : Function.Bijective (paired W W l) := by
  have inj : Function.Injective (paired W W l) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact Subtype.ext (h x x.property fun y hy => LinearMap.congr_fun hx ⟨y,hy⟩)
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp inj⟩

/-- A perturbation stays nonsingular on W if we avoid a finite spectrum. -/
private theorem perturb {W : Space} [FiniteDimensional ℚ W] {l : Functional}
    (h : Perfect W l) (g : Functional) : ∃ t : ℚ, Perfect W (g - t • l) := by
  let e := LinearEquiv.ofBijective (paired W W l) h.bijective
  let T : End ℚ W := e.symm.toLinearMap.comp (paired W W g)
  obtain ⟨t, ht⟩ := T.finite_hasEigenvalue.exists_notMem
  refine ⟨t, fun x hx hz => ?_⟩
  let u : W := ⟨x,hx⟩
  have hu : paired W W g u = e (t • u) := by
    rw [map_smul]
    ext y
    exact sub_eq_zero.mp (hz y y.property)
  by_contra hn
  apply ht
  apply End.hasEigenvalue_of_hasEigenvector (x := u)
  refine End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_,
    fun he => hn (congrArg Subtype.val he)⟩
  change e.symm (paired W W g u) = _
  rw [hu, e.symm_apply_apply]

/-- Add a vector in the radical. Division by x lets us prescribe g(x ·)
exactly, so the new line is orthogonal to W and has nonzero square. -/
private theorem enlarge {W : Space} [FiniteDimensional ℚ W] {l : Functional}
    (h : Perfect W l) {x : ℝ} (hx : x ∉ W) (hxx : l (x*x) = 0)
    (hxW : ∀ y ∈ W, l (x*y) = 0) :
    ∃ f, Perfect (W ⊔ Submodule.span ℚ {x}) f := by
  have hn : x ≠ 0 := fun e => hx (e.symm ▸ W.zero_mem)
  obtain ⟨p,hp,hker⟩ := Submodule.exists_le_ker_of_notMem hx
  let g := p.comp (LinearMap.mul ℚ ℝ x⁻¹)
  have hg (y : ℝ) : g (x*y) = p y := by
    change p (x⁻¹ * (x*y)) = _
    rw [inv_mul_cancel_left₀ hn]
  obtain ⟨t,ht⟩ := perturb h g
  let f := g - t • l
  have hf (y : ℝ) (hy : y ∈ W) : f (y*x) = 0 := by
    change g (y*x) - t • l (y*x) = 0
    rw [mul_comm, hg, hxW y hy, smul_zero, sub_zero]
    exact hker hy
  have hfx : f (x*x) ≠ 0 := by
    change g (x*x) - t • l (x*x) ≠ 0
    rwa [hg, hxx, smul_zero, sub_zero]
  refine ⟨f, fun z hz he => ?_⟩
  obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hc := he x (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
  rw [add_mul, smul_mul_assoc, map_add, hf y hy, zero_add, map_smul] at hc
  have : c = 0 := (smul_eq_zero.mp hc).resolve_right hfx
  rw [this, zero_smul, add_zero] at he ⊢
  exact ht y hy fun v hv => he v (Submodule.mem_sup_left hv)

/-- Every finite rational subspace of the reals admits a perfect product pairing. -/
theorem perfect_exists (U : Space) [FiniteDimensional ℚ U] : ∃ l, Perfect U l := by
  let P := fun n => ∃ W : Space, W ≤ U ∧ finrank ℚ W = n ∧ ∃ l, Perfect W l
  have base : P 0 := ⟨⊥,bot_le,by simp,0,fun _ hx _ => hx⟩
  obtain ⟨W,hw,hd,l,hl⟩ := Nat.findGreatest_spec (Nat.zero_le (finrank ℚ U)) base
  have : FiniteDimensional ℚ W :=
    FiniteDimensional.of_injective (Submodule.inclusion hw) (Submodule.inclusion_injective hw)
  refine ⟨l, fun x hx he => ?_⟩
  by_cases h : x ∈ W
  · exact hl x h fun y hy => he y (hw hy)
  obtain ⟨f,hf⟩ := enlarge hl h (he x hx) (fun y hy => he y (hw hy))
  let V := W ⊔ Submodule.span ℚ {x}
  have hv : V ≤ U := sup_le hw (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have : FiniteDimensional ℚ V :=
    FiniteDimensional.of_injective (Submodule.inclusion hv) (Submodule.inclusion_injective hv)
  have lt : W < V := lt_of_le_not_ge le_sup_left
    (fun e => h (e (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))))
  have hmax := Nat.le_findGreatest (Submodule.finrank_mono hv)
    (show P (finrank ℚ V) from ⟨V,hv,rfl,f,hf⟩)
  exact False.elim ((Submodule.finrank_lt_finrank_of_lt lt).not_ge (hmax.trans_eq hd.symm))

end Channel

#print axioms Channel.perfect_exists
