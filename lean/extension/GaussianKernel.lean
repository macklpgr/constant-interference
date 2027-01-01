import Mixture

/-!
Section 5. Convert the actual Gaussian block density, indexed by
(receive coordinate, time), to the finite output channel of a Borel
symbol decision. No independence of the noiseless input word is needed.
-/

noncomputable section
namespace Channel
open MeasureTheory Finset ProbabilityTheory
open scoped Classical NNReal

variable {d n : ℕ} {Y : Type} [Fintype Y]

/-- A one-use decision kernel at a fixed noiseless vector. -/
def hardLaw (q : (Fin d → ℝ) → Y) (hq : ∀ z, MeasurableSet {y | q y = z})
    (x : Fin d → ℝ) : Law Y where
  w z := chance 1 x {y | q y = z}
  nonneg _ := chance_nonneg _ _ _
  total := decoder_total one_ne_zero _ _ hq

def slot (x : Fin d × Fin n → ℝ) (t : Fin n) (l : Fin d) := x (l,t)

theorem measurable_slot (t : Fin n) :
    Measurable (fun x : Fin d × Fin n → ℝ => slot x t) :=
  Measurable.of_eval fun l => measurable_pi_apply (l,t)

def readWord (q : (Fin d → ℝ) → Y) (y : Fin d × Fin n → ℝ) (t : Fin n) :=
  q (slot y t)

/-- The coordinates are grouped by time without changing Lebesgue volume. -/
def packTime (d n : ℕ) : (Fin n → Fin d → ℝ) ≃ᵐ (Fin d × Fin n → ℝ) where
  toFun z p := z p.2 p.1
  invFun := slot
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun p =>
    (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
  measurable_invFun := Measurable.of_eval measurable_slot

theorem packTime_volume (d n : ℕ) : MeasurePreserving (packTime d n) volume volume := by
  refine ⟨(packTime d n).measurable, ?_⟩
  rw [volume_pi (α := fun _ : Fin d × Fin n => ℝ)]
  refine (Measure.pi_eq fun s _ => ?_).symm
  have h : packTime d n ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun t : Fin n => Set.univ.pi (fun l : Fin d => s (l,t))) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Prod.forall]
    exact ⟨fun h t l => h l t, fun h l t => h t l⟩
  rw [MeasurableEquiv.map_apply, h, volume_pi_pi, Fintype.prod_prod_type]
  simp_rw [volume_pi_pi]
  exact Finset.prod_comm

omit [Fintype Y] in
theorem readWord_borel (q : (Fin d → ℝ) → Y) (hq : ∀ z, MeasurableSet {y | q y = z})
    (z : Fin n → Y) : MeasurableSet {y | readWord q y = z} := by
  have h : {y | readWord q y = z} =
      ⋂ t, (fun y : Fin d × Fin n → ℝ => slot y t) ⁻¹' {u | q u = z t} := by
    ext y
    simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_preimage, funext_iff, readWord]
  rw [h]
  exact MeasurableSet.iInter fun t => (hq _).preimage (measurable_slot t)

/-- The probability of a specific hard-decision word factors over time. -/
theorem chance_readWord (q : (Fin d → ℝ) → Y) (hq : ∀ z, MeasurableSet {y | q y = z})
    (x : Fin d × Fin n → ℝ) (z : Fin n → Y) :
    chance 1 x {y | readWord q y = z} = ∏ t, (hardLaw q hq (slot x t)).w (z t) := by
  let f (t : Fin n) := Set.indicator {u | q u = z t} (density 1 (slot x t))
  have hf (t : Fin n) : (hardLaw q hq (slot x t)).w (z t) = ∫ u, f t u :=
    (integral_indicator (hq _)).symm
  simp_rw [hf]
  rw [← integral_fintype_prod_volume_eq_prod f, chance,
    ← integral_indicator (readWord_borel q hq z), ← (packTime_volume d n).integral_comp']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  change (Set.indicator {y | readWord q y = z} (density 1 x)) (packTime d n u) =
    ∏ t, f t (u t)
  have e : readWord q (packTime d n u) = z ↔ ∀ t, q (u t) = z t := funext_iff
  simp only [Set.indicator, Set.mem_ofPred, e, f, Finset.prod_ite_zero, mem_univ,
    forall_true_left, density, Fintype.prod_prod_type]
  split
  · exact Finset.prod_comm
  · rfl


variable {J M : Type} [Fintype J]

omit [Fintype J] in
theorem post_borel (q : (J → ℝ) → Y) (hq : ∀ z, MeasurableSet {y | q y = z})
    (f : Y → M) (m : M) : MeasurableSet {y | f (q y) = m} := by
  have eq : {y | f (q y) = m} = ⋃ z : {z // f z = m}, {y | q y = z.val} := by
    ext y
    simp only [Set.mem_ofPred, Set.mem_iUnion]
    exact ⟨fun h => ⟨⟨q y,h⟩,rfl⟩, fun ⟨z,h⟩ => (congrArg f h).trans z.property⟩
  rw [eq]
  exact MeasurableSet.iUnion fun z => hq z.val

theorem chance_post (q : (J → ℝ) → Y) (hq : ∀ z, MeasurableSet {y | q y = z})
    (f : Y → M) (x : J → ℝ) (m : M) :
    chance 1 x {y | f (q y) = m} = ∑ z with f z = m, chance 1 x {y | q y = z} := by
  simp only [chance, ← integral_indicator (post_borel q hq f m), ← integral_indicator (hq _)]
  rw [← integral_finsetSum _ (fun z _ => (density_integrable one_ne_zero x).indicator (hq z))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [Set.indicator, Set.mem_ofPred, sum_ite_eq, mem_filter, mem_univ, true_and]

/-- The decoder may operate jointly on the entire finite output word. -/
theorem chance_decode (q : (Fin d → ℝ) → Y) (hq : ∀ z, MeasurableSet {y | q y = z})
    (f : (Fin n → Y) → M) (x : Fin d × Fin n → ℝ) (m : M) :
    chance 1 x {y | f (readWord q y) = m} =
      (productLaw (fun t => hardLaw q hq (slot x t))).mass f m := by
  rw [chance_post _ (readWord_borel q hq)]
  exact sum_congr rfl fun z _ => chance_readWord q hq x z

#print axioms packTime_volume
#print axioms chance_readWord
#print axioms chance_decode

end Channel
