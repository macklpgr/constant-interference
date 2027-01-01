import OperationalLimit

/-! Extension to random seeds. For each seed the code is deterministic and local.
Only the energy and error functions on the seed space need to be integrable. -/
noncomputable section
namespace Channel
open MeasureTheory Finset Filter Real Metric
open scoped Classical Topology

variable {I : Type} [Fintype I] {s r : I → ℕ}

/-- The seed law mixes entire deterministic codes of common length and sizes.
It can model private randomness or even common randomness independent of the
messages and the channel noise. -/
def seededCapacity (a : Gains s r) (P : ℝ) : Set (I → ℝ) :=
  {R | (∀ i, 0 ≤ R i) ∧ ∀ η : ℝ, 0 < η → ∀ L : ℕ,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∃ (N : ℕ) (m : I → ℕ) (c : Ω → Block s r), L ≤ N ∧ 0 < N ∧
      (∀ z, (c z).n = N ∧ (c z).size = m) ∧
      ∀ i, R i ≤ Law.bits (m i) / N + η ∧
        Integrable (fun z => (c z).energy i) μ ∧
        (∫ z, (c z).energy i ∂μ) ≤ N * P ∧
        Integrable (fun z => (c z).err a i) μ ∧ (∫ z, (c z).err a i ∂μ) ≤ η}

def seededNormalized (a : Gains s r) (P : ℝ) :=
  (fun R i => R i / scale P) '' seededCapacity a P

theorem deterministic_subset (a : Gains s r) (P : ℝ) :
    capacity a P ⊆ seededCapacity a P := by
  intro R hR
  refine ⟨hR.1,fun η he L => ?_⟩
  obtain ⟨c,hL,hc⟩ := hR.2 η he L
  refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,c.n,c.size,
    fun _ => c,hL,c.pos,fun _ => ⟨rfl,rfl⟩,fun i => ?_⟩
  exact ⟨(hc i).2.2,integrable_const _,by simpa using (hc i).1,
    integrable_const _,by simpa using (hc i).2.1⟩

def inflation (I : Type) [Fintype I] : ℝ := 2 * Fintype.card I + 1

theorem Block.error_nonneg (a : Gains s r) (c : Block s r) (i : I) : 0 ≤ c.err a i := by
  refine sum_nonneg fun x _ => mul_nonneg (c.prob.nonneg x) (sub_nonneg.mpr ?_)
  refine le_trans ?_ (decoder_total (v := 1) (by norm_num) (c.wave a i x) (c.dec i) (c.borel i)).le
  exact single_le_sum (f := fun m => chance 1 (c.wave a i x) {y | c.dec i y = m})
    (fun _ _ => chance_nonneg _ _ _) (mem_univ (x i))

theorem select_seed (a : Gains s r) {P : ℝ} (hp : 0 < P) :
    seededCapacity a P ⊆ capacity a (inflation I * P) := by
  intro R hR
  refine ⟨hR.1,fun η he L => ?_⟩
  let C := inflation I
  have hC : 1 ≤ C := by unfold C inflation; simp
  have hc : 0 < C := by linarith
  let ε := η/C
  have hε : 0 < ε := div_pos he hc
  obtain ⟨Ω,ms,μ,hμ,N,m,c,hL,hn,hsize,h⟩ := hR.2 ε hε L
  let E := fun i z => (c z).energy i / (N * P)
  let D := fun i z => (c z).err a i / ε
  have hnp : 0 < N * P := by positivity
  have hi (i) : Integrable (fun z => E i z + D i z) μ :=
    ((h i).2.1.div_const _).add ((h i).2.2.2.1.div_const _)
  have hmean (i) : (∫ z, E i z + D i z ∂μ) ≤ 2 := by
    unfold E D
    rw [integral_add ((h i).2.1.div_const _) ((h i).2.2.2.1.div_const _),
      integral_div,integral_div]
    exact (add_le_add ((div_le_one hnp).mpr (h i).2.2.1)
      ((div_le_one hε).mpr (h i).2.2.2.2)).trans (by norm_num)
  have hex : ∃ z, ∑ i, (E i z + D i z) ≤ C := by
    by_contra! hh
    have hu := integral_mono (μ := μ) (integrable_const C)
      (integrable_finsetSum _ (fun i _ => hi i)) (fun z => (hh z).le)
    rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i)] at hu
    have ht := hu.trans (sum_le_sum (fun i _ => hmean i))
    rw [sum_const,card_univ,nsmul_eq_mul] at ht
    unfold C inflation at ht
    linarith
  obtain ⟨z,hz⟩ := hex
  have hE (i) : 0 ≤ E i z := div_nonneg (sum_nonneg fun x _ =>
    mul_nonneg (Law.nonneg _ _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)) hnp.le
  have hD (i) : 0 ≤ D i z := div_nonneg (Block.error_nonneg _ _ _) hε.le
  refine ⟨c z,(hsize z).1.symm ▸ hL,fun i => ?_⟩
  have ht := (single_le_sum (f := fun i => E i z + D i z)
    (fun j _ => add_nonneg (hE j) (hD j)) (mem_univ i)).trans hz
  have hu := (div_le_iff₀ hnp).mp (show E i z ≤ C by linarith [hD i])
  have hv := (div_le_iff₀ hε).mp (show D i z ≤ C by linarith [hE i])
  refine ⟨?_,hv.trans_eq (mul_div_cancel₀ _ hc.ne'),?_⟩
  · rw [(hsize z).1,mul_left_comm]
    exact hu
  unfold Block.rate
  rw [(hsize z).1,(hsize z).2]
  exact (h i).1.trans (add_le_add le_rfl (div_le_self he.le hC))

theorem seeded_limit (a : Gains s r) :
    Tendsto (fun P => hausdorffDist (seededNormalized a P) (region a)) atTop (𝓝 0) := by
  let C := inflation I
  have hc : 1 ≤ C := by unfold C inflation; simp
  have hc' : 0 < C := by linarith
  have hn : 0 ≤ scale C := div_nonneg (log_nonneg hc) (by positivity)
  have htop : Tendsto (fun P : ℝ => C*P) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b/C)] with P h
    exact (div_le_iff₀' hc').mp h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  have hb : ∀ᶠ P in atTop, ∀ i, ((r i:ℝ)+δ) * scale C ≤ δ * scale P := by
    apply eventually_all.mpr
    intro i
    filter_upwards [scale_top.eventually (eventually_ge_atTop (((r i:ℝ)+δ)*scale C/δ))]
      with P h
    exact (div_le_iff₀' hd).mp h
  filter_upwards [htop.eventually (operational_outer a hd),hb,
    operational_inner (achieve a) hd,scale_top.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with P ho hB hi hs hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (show 0 ≤ δ+δ by positivity) ?_ ?_)
    (by unfold δ; linarith)
  · rintro _ ⟨R,hR,rfl⟩
    let y := fun i => R i / scale (C * P)
    obtain ⟨z,hz,hdz⟩ := ho y ⟨R,select_seed a hp hR,rfl⟩
    refine ⟨z,subset_closure hz,(dist_triangle _ y _).trans (add_le_add ?_ hdz)⟩
    rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hd.le] at hdz ⊢
    intro i
    have hu : z i ≤ (r i:ℝ) := by
      rcases hz with rfl|⟨w,_,hw⟩
      · exact Nat.cast_nonneg _
      exact (hw i).2.trans (w.corner_bounds a i).2
    have ht := hdz i
    rw [Pi.sub_apply,Real.norm_eq_abs] at ht
    have h₁ : y i ≤ (r i:ℝ)+δ := by linarith [(abs_le.mp ht).2]
    have h₂ : scale (C*P) = scale C + scale P := by
      rw [scale,log_mul hc'.ne' hp.ne',add_div]; rfl
    have h₃ : 0 < scale (C*P) := by linarith
    have hy : 0 ≤ y i := div_nonneg (hR.1 i) h₃.le
    have h₄ : R i = y i * (scale C + scale P) := by
      rw [← h₂]; exact (div_mul_cancel₀ _ h₃.ne').symm
    change ‖R i / scale P - y i‖ ≤ δ
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr
      ((le_div_iff₀ hs).mpr (by linarith [mul_nonneg hy hn]))),
      sub_le_iff_le_add,div_le_iff₀ hs]
    linarith [mul_le_mul_of_nonneg_right h₁ hn,hB i]
  · intro y hy
    obtain ⟨_,⟨R,hR,rfl⟩,ht⟩ := hi y hy
    exact ⟨_,⟨R,deterministic_subset _ _ hR,rfl⟩,ht.trans (by linarith)⟩

end Channel
#print axioms Channel.select_seed
#print axioms Channel.seeded_limit
