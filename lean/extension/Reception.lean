import Mixture

noncomputable section
namespace Channel
open Real Finset Filter MeasureTheory Metric
open scoped Classical Topology

variable {Ω J A : Type} [Fintype Ω] [Fintype J]

theorem recenter (x : J → ℝ) (L : ℝ) :
    chance 1 x (closedBall x L) = chance 1 (0 : J → ℝ) (closedBall 0 L) := by
  simp only [chance, ← integral_indicator measurableSet_closedBall]
  rw [← integral_add_right_eq_self (fun y => (closedBall x L).indicator (density 1 x) y) x]
  apply integral_congr_ae
  filter_upwards with y
  simp [Set.indicator,mem_closedBall,dist_eq_norm,density,ProbabilityTheory.gaussianPDFReal]

theorem gaussian_tight (J : Type) [Fintype J] {η : ℝ} (he : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ x : J → ℝ, 1 - η ≤ chance 1 x (closedBall x L) := by
  have h := tendsto_setIntegral_of_monotone (s := fun L : ℝ => closedBall (0 : J → ℝ) L)
    (fun _ => measurableSet_closedBall) (fun _ _ h => closedBall_subset_closedBall h)
    (density_integrable (v := 1) (by norm_num) (0 : J → ℝ)).integrableOn
  have hall : (⋃ L : ℝ, closedBall (0 : J → ℝ) L) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨dist x 0,mem_closedBall.mpr le_rfl⟩
  rw [hall,setIntegral_univ,density_total (by norm_num)] at h
  filter_upwards [h.eventually (lt_mem_nhds (show 1-η < 1 by linarith))] with L hL x
  rw [recenter]
  exact hL.le

/-- A measurable decoder from finitely many acceptance balls. -/
theorem readout [Nonempty Ω] (x : Ω → J → ℝ) (z : Ω → A) (G : Ω → Prop) (L : ℝ)
    (h : ∀ i j, G i → G j → dist (x i) (x j) ≤ 2*L → z i = z j) :
    ∃ d : (J → ℝ) → A, (∀ a, MeasurableSet {y | d y = a}) ∧
      ∀ i, G i → closedBall (x i) L ⊆ {y | d y = z i} := by
  let B (i) := if G i then closedBall (x i) L else ∅
  have hb (i) : MeasurableSet (B i) := by unfold B; split <;> simp [measurableSet_closedBall]
  let pattern (y) : Set Ω := {i | y ∈ B i}
  let pick (s : Set Ω) := if e : s.Nonempty then e.choose else Classical.arbitrary Ω
  refine ⟨fun y => z (pick (pattern y)),fun a => ?_,?_⟩
  · have hm (s : Set Ω) : MeasurableSet {y | pattern y = s} := by
      have eq : {y | pattern y = s} = ⋂ i, (if i ∈ s then B i else (B i)ᶜ) := by
        ext y
        simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.ext_iff]
        apply forall_congr'
        intro i
        by_cases t : i ∈ s <;> simp [pattern,t]
      rw [eq]
      exact MeasurableSet.iInter fun i => by split; exacts [hb i,(hb i).compl]
    have eq : {y | z (pick (pattern y)) = a} =
        ⋃ s : {s : Set Ω // z (pick s) = a}, {y | pattern y = s.val} := by
      ext y
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
      exact ⟨fun hy => ⟨⟨_,hy⟩,rfl⟩,fun ⟨s,hs⟩ => hs.symm ▸ s.property⟩
    rw [eq]
    exact MeasurableSet.iUnion fun s => hm _
  · intro i hi y hy
    have hn : (pattern y).Nonempty := ⟨i,by simpa [pattern,B,hi] using hy⟩
    have hp : y ∈ B (pick (pattern y)) := by
      change pick (pattern y) ∈ pattern y
      simp only [pick,dite_eq_left hn]
      exact hn.choose_spec
    unfold B at hp
    split at hp
    next hg =>
      exact h _ _ hg hi ((dist_triangle _ y _).trans (by
        rw [dist_comm _ y]
        linarith [mem_closedBall.mp hp,mem_closedBall.mp hy]))
    exact hp.elim

end Channel
