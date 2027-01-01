import Mixture
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Passage from sparse powers to all high powers and the Hausdorff limit. -/
noncomputable section
open scoped Classical Topology
open Filter Real Metric
namespace Channel

variable {I : Type} [Fintype I] {s r : I → ℕ} {a : Gains s r} {P Q : ℝ}

lemma capacity_mono (hp : P ≤ Q) : capacity a P ⊆ capacity a Q := by
  intro R hR
  refine ⟨hR.1,fun η hη L => ?_⟩
  obtain ⟨c,hc,u⟩ := hR.2 η hη L
  exact ⟨c,hc,fun i => ⟨(u i).1.trans (mul_le_mul_of_nonneg_left hp (by positivity)),(u i).2⟩⟩

lemma capacity_down {x y : I → ℝ} (hy : y ∈ capacity a P)
    (h : ∀ i, x i ∈ Set.Icc 0 (y i)) : x ∈ capacity a P := by
  refine ⟨fun i => (h i).1,fun η hη L => ?_⟩
  obtain ⟨c,hc,u⟩ := hy.2 η hη L
  exact ⟨c,hc,fun i => ⟨(u i).1,(u i).2.1,(h i).2.trans (u i).2.2⟩⟩

theorem closed_capacity (a : Gains s r) (P : ℝ) : IsClosed (capacity a P) := by
  apply isClosed_of_closure_subset
  intro x hx
  have near (δ : ℝ) (hδ : 0 < δ) : ∃ R ∈ capacity a P, ∀ i, |x i - R i| < δ := by
    obtain ⟨y,hy,dist⟩ := mem_closure_iff.mp hx _ hδ
    refine ⟨y,hy,fun i => ?_⟩
    rw [dist_eq_norm] at dist
    exact (norm_le_pi_norm (x-y) i).trans_lt dist
  constructor
  · intro i
    by_contra! hi
    obtain ⟨R,hR,h⟩ := near _ (neg_pos.mpr hi)
    linarith [(abs_lt.mp (h i)).1,hR.1 i]
  intro η hη L
  obtain ⟨R,hR,h⟩ := near _ (half_pos hη)
  obtain ⟨c,hc,u⟩ := hR.2 _ (half_pos hη) L
  refine ⟨c,hc,fun i => ⟨(u i).1,(u i).2.1.trans (half_le_self hη.le),?_⟩⟩
  linarith [(abs_lt.mp (h i)).2,(u i).2.2]

def silent (s r : I → ℕ) (L : ℕ) : Block s r where
  n := L+1
  pos := Nat.succ_pos L
  size _ := 1
  active _ := by decide
  enc _ _ _ _ := 0
  dec _ _ := 0
  borel _ m := by simp [Subsingleton.elim (0 : Fin 1) m]

lemma zero_capacity (a : Gains s r) (hp : 0 ≤ P) : 0 ∈ capacity a P := by
  refine ⟨fun _ => le_rfl,fun η hη L => ⟨silent s r L,Nat.le_succ L,fun i => ?_⟩⟩
  refine ⟨?_,?_,?_⟩
  · simp only [Block.energy,silent,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      Finset.sum_const_zero,mul_zero]
    positivity
  · have h (x : (silent s r L).All) :
        {y | (silent s r L).dec i y = x i} = Set.univ :=
      Set.eq_univ_of_forall fun _ => Subsingleton.elim (α := Fin 1) _ _
    simpa only [Block.err,averageError,h,chance,MeasureTheory.setIntegral_univ,
      density_total (by norm_num : (1 : NNReal) ≠ 0),sub_self,mul_zero,
      Finset.sum_const_zero,Pi.zero_apply] using hη.le
  · simpa [Block.rate,silent,Law.bits] using hη.le

def sparsePower (D δ : ℝ) (k : ℕ) : ℝ := (2:ℝ) ^ (2 * k * (D + 2*δ))

/-- A coding input only for an individual finite experiment at a discrete sequence
of powers. The outer bound needs no such input. -/
def SparseCodes (a : Gains s r) : Prop :=
  ∀ w : Source s, 0 < w.peak a → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ k : ℕ in atTop, ∃ R ∈ capacity a (sparsePower (w.peak a) δ k),
      ∀ i, k * (w.gain a i - δ) ≤ R i

lemma floor_power {D δ : ℝ} (hp : 0 < P) (ht : 0 < scale P) (hd : 0 < D) (hδ : 0 < δ) :
    let k := ⌊scale P / (D+2*δ)⌋₊
    sparsePower D δ k ≤ P ∧ k * D ≤ scale P ∧ scale P ≤ ((k:ℝ) + 1) * (D+2*δ) := by
  intro k
  have h : 0 < D + 2*δ := by positivity
  have hl : k * (D+2*δ) ≤ scale P :=
    (le_div_iff₀ h).mp (Nat.floor_le (by positivity))
  refine ⟨?_,(mul_le_mul_of_nonneg_left (by linarith : D ≤ D+2*δ)
    (Nat.cast_nonneg k)).trans hl,((div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)).le⟩
  rw [sparsePower,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.log_le_log_iff (Real.exp_pos _) hp,Real.log_exp]
  have := (le_div_iff₀ (by positivity : 0 < 2*log 2)).mp hl
  linarith only [this]

lemma sparse_to_box (codes : SparseCodes a) {x : I → ℝ}
    (hx : x ∈ boxes a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P in atTop, ∃ y ∈ normalized a P, dist x y ≤ ε := by
  rcases hx with rfl|⟨w,hd,hx⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with P hp
    exact ⟨_,⟨0,zero_capacity a hp,rfl⟩,by simp [show (fun _ : I => (0:ℝ)) = 0 from rfl,hε.le]⟩
  obtain ⟨M,hM⟩ := uniform_nat fun i => (r i:ℝ)
  let D := w.peak a
  let δ := D * ε / (4 * M + 4)
  have hD : 0 < D := hd
  have hδ : 0 < δ := by unfold δ; positivity
  have err (i : I) : δ + w.corner a i * (2 * δ) ≤ ε/2 * D := by
    have e : δ * (4 * M + 4) = D * ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hδ,e,mul_le_mul_of_nonneg_right ((w.corner_bounds a i).2.trans (hM i)) hδ.le]
  let k := fun P => ⌊scale P / (D+2*δ)⌋₊
  have grows : Tendsto k atTop atTop :=
    tendsto_nat_floor_atTop.comp (scale_top.atTop_div_const (by positivity))
  have large := scale_top.eventually (eventually_ge_atTop ((M * (D+2*δ)) / (ε/2)))
  filter_upwards [eventually_gt_atTop (0:ℝ),scale_top.eventually (eventually_gt_atTop 0),
    grows.eventually (codes w hd δ hδ),large] with P hp ht hc hg
  obtain ⟨R,hR,hr⟩ := hc
  obtain ⟨h1,h2,h3⟩ := floor_power hp ht hD hδ
  let z : I → ℝ := fun i => min (x i * scale P) (R i)
  have hz : z ∈ capacity a P := capacity_down (capacity_mono h1 hR) fun i =>
    ⟨le_min (mul_nonneg (hx i).1 ht.le) (hR.1 i),min_le_right _ _⟩
  refine ⟨_,⟨z,hz,rfl⟩,?_⟩
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hε.le).mpr
  intro i
  have u : z i / scale P ≤ x i := (div_le_iff₀ ht).mpr (min_le_left _ _)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u),sub_le_comm]
  apply (le_div_iff₀ ht).mpr
  refine le_min (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) ht.le) ?_
  have p1 := mul_le_mul_of_nonneg_right (hx i).2 ht.le
  have p3 := mul_le_mul_of_nonneg_right ((w.corner_bounds a i).2.trans (hM i))
    (by positivity : 0 ≤ D + 2*δ)
  have p4 := (div_le_iff₀ (half_pos hε)).mp hg
  have p5 := mul_le_mul_of_nonneg_right (err i) (Nat.cast_nonneg (α := ℝ) (k P))
  have p6 := mul_le_mul_of_nonneg_right h2 hε.le
  have p7 := hr i
  rw [w.gain_eq] at p7
  change (k P:ℝ) * (w.corner a i * D - δ) ≤ R i at p7
  change (k P:ℝ) * D * ε ≤ scale P * ε at p6
  change scale P ≤ ((k P:ℝ)+1)*(D+2*δ) at h3
  have p8 := mul_le_mul_of_nonneg_left h3 (w.corner_bounds a i).1
  linarith only [p1,p3,p4,p5,p6,p7,p8]

theorem operational_inner (codes : SparseCodes a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P in atTop, ∀ x ∈ region a, ∃ y ∈ normalized a P, dist x y ≤ ε := by
  have h := half_pos hε
  obtain ⟨t,cover⟩ := (compact_region a).elim_finite_subcover
    (fun y : boxes a => ball y.val (ε/2)) (fun _ => isOpen_ball) (by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := mem_closure_iff.mp hx _ h
      exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩)
  have at_once := (eventually_all_finite t.finite_toSet).mpr
    (fun y _ => sparse_to_box codes y.property h)
  filter_upwards [at_once] with P hp x hx
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (cover hx)
  obtain ⟨hyt,hxy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨z,hz,d⟩ := hp y hyt
  exact ⟨z,hz,(dist_triangle x y.val z).trans
    ((add_le_add (mem_ball.mp hxy).le d).trans_eq (add_halves _))⟩

theorem hausdorff (codes : SparseCodes a) :
    Tendsto (fun P => hausdorffDist (normalized a P) (region a)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := half_pos hε
  filter_upwards [operational_outer a h,operational_inner codes h] with P ho hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply hausdorffDist_le_of_mem_dist h.le _ hi
  intro x hx
  obtain ⟨y,hy,d⟩ := ho x hx
  exact ⟨y,subset_closure hy,d⟩

#print axioms closed_capacity
#print axioms zero_capacity
#print axioms operational_inner
#print axioms hausdorff

end Channel
