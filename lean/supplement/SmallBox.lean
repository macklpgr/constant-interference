import Channel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A finite trigonometric majorant for the simultaneous near-return event.
This needs only an upper bound, so no weak convergence theorem is required. -/
noncomputable section
namespace Channel
open MeasureTheory Real Finset Table
open scoped Classical

attribute [local instance] Measure.Subtype.measureSpace

theorem dilation_probability : IsProbabilityMeasure (volume : Measure Dilation) := by
  constructor
  rw [Measure.Subtype.volume_univ nullMeasurableSet_Icc, Real.volume_Icc]
  simp

attribute [local instance] dilation_probability

private theorem oscillation {c : ℝ} (hc : c ≠ 0) :
    (∫ d : Dilation, cos (c * (d : ℝ))) ≤ |c|⁻¹ := by
  rw [integral_subtype measurableSet_Icc (fun t : ℝ => cos (c*t)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left cos hc, integral_cos,
    mul_one, mul_zero, sin_zero, sub_zero, smul_eq_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_inv]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

variable {D : Type} [Fintype D]

private def energy (p : D → ℝ) : ℝ :=
  ∑ i, ∑ j, cos (p i - p j)

private theorem energy_eq (p : D → ℝ) :
    energy p = (∑ i, cos (p i))^2 + (∑ i, sin (p i))^2 := by
  simp only [energy, cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul, sq]

private theorem mean_energy [Nonempty D] (w : D → ℝ) (hw : Function.Injective w) :
    ∃ L : ℕ, ∀ z : ℤ, (L : ℤ) < |z| →
      (∫ d : Dilation, energy (fun i => w i * z * (d : ℝ))) ≤ 2 * Fintype.card D := by
  let N := (Fintype.card D : ℝ)
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨L,hL⟩ := uniform_nat (fun ij : D × D => N / |w ij.1 - w ij.2|)
  refine ⟨L, fun z hz => ?_⟩
  let f := fun (i j : D) (d : Dilation) => cos ((w i - w j) * z * (d : ℝ))
  have hi (i j : D) : Integrable (f i j) := by
    exact (show Continuous (f i j) by unfold f; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb (i j : D) : (∫ d, f i j d) ≤ (if i = j then 1 else 0) + N⁻¹ := by
    by_cases h : i = j
    · simp [h, f, hn.le]
    rw [ite_eq_right h, zero_add]
    have hpos := abs_pos.mpr (sub_ne_zero.mpr (hw.ne h))
    have hzr : (L : ℝ) < |(z : ℝ)| := by exact_mod_cast hz
    have hc : N ≤ |(w i - w j) * z| := by
      rw [abs_mul, mul_comm]
      exact (div_le_iff₀ hpos).mp ((hL (i,j)).trans hzr.le)
    exact (oscillation (abs_pos.mp (hn.trans_le hc))).trans (by
      simpa only [one_div] using one_div_le_one_div_of_le hn hc)
  have he (d : Dilation) : energy (fun i => w i * z * (d : ℝ)) = ∑ i, ∑ j, f i j d := by
    simp only [energy, f, sub_mul]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  calc
    _ ≤ ∑ _i : D, (2 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      refine (sum_le_sum (s := univ) (fun j _ => hb i j)).trans ?_
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      change _ + N * N⁻¹ ≤ _
      rw [mul_inv_cancel₀ hn.ne']
      norm_num
    _ = _ := by simp [mul_comm]

/-- On a set where all phases are near multiples of 2π, the square of the
exponential sum is large. Off the set it is still nonnegative. -/
private theorem coherent_bound [Nonempty D] (w : D → ℝ) (hw : Function.Injective w) :
    ∃ L : ℕ, ∀ z : ℤ, (L : ℤ) < |z| → ∀ S : Set Dilation, MeasurableSet S →
      (∀ d ∈ S, ∀ i, ∃ m : ℤ, |w i * z * (d : ℝ) - m * (2 * π)| ≤ 1) →
      volume.real S ≤ 8 / (Fintype.card D : ℝ) := by
  obtain ⟨L,hL⟩ := mean_energy w hw
  refine ⟨L, fun z hz S hs h => ?_⟩
  let N := (Fintype.card D : ℝ)
  have hn : 0 < N := by unfold N; positivity
  let p := fun (d : Dilation) i => w i * z * (d : ℝ)
  have hi : Integrable (fun d => energy (p d)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold energy p
    fun_prop
  have he : S.indicator (fun _ => (N/2)^2) ≤ fun d => energy (p d) := by
    intro d
    simp only [energy_eq]
    by_cases hd : d ∈ S
    · rw [Set.indicator_of_mem hd]
      have hh : N/2 ≤ ∑ i, cos (p d i) := by
        calc
          _ = ∑ _i : D, (1/2 : ℝ) := by simp [N, div_eq_mul_inv]
          _ ≤ _ := by
            refine sum_le_sum fun i _ => ?_
            obtain ⟨m,hm⟩ := h d hd i
            rw [← cos_sub_int_mul_two_pi _ m]
            refine le_trans ?_ one_sub_sq_div_two_le_cos
            have hh : (p d i - m * (2 * π))^2 ≤ 1 := by
              simpa [sq_abs, p] using pow_le_pow_left₀ (abs_nonneg _) hm 2
            linarith
      exact (pow_le_pow_left₀ (by positivity) hh 2).trans (le_add_of_nonneg_right (sq_nonneg _))
    · rw [Set.indicator_of_notMem hd]
      positivity
  have bound := (integral_mono ((integrable_const _).indicator hs) hi he).trans (hL z hz)
  rw [integral_indicator_const _ hs, smul_eq_mul] at bound
  apply (le_div_iff₀ hn).mpr
  apply (mul_le_mul_iff_left₀ hn).mp
  change volume.real S * (N/2)^2 ≤ 2*N at bound
  linarith

variable {H : Type} [Fintype H] {N M : ℕ}

private def freq (M : ℕ) (v : H → ℝ) (i : H → Fin N) : ℝ :=
  (∑ h, ((i h).val : ℝ) * v h) * (2 * π / M)

private theorem freq_injective {v : H → ℝ} (hv : LinearIndependent ℚ v) (hm : 0 < M) :
    Function.Injective (freq (N := N) M v) := by
  intro i j he
  have hp : (2 * π / (M : ℝ)) ≠ 0 := by positivity
  have eq := mul_right_cancel₀ hp he
  have h : ∑ h, ((i h).val : ℚ) • v h = ∑ h, ((j h).val : ℚ) • v h := by
    simpa only [Rat.smul_def, Rat.cast_natCast] using eq
  funext k
  apply Fin.ext
  exact_mod_cast Fintype.linearIndependent_iffₛ.mp hv _ _ h k

private theorem close_phase {v : H → ℝ} {r d : ℝ} {z : ℤ} (hm : 0 < M)
    (hs : (Fintype.card H : ℝ) * (N * r) * (2 * π) ≤ M)
    (hb : ∀ h, ∃ m : ℤ, |(M : ℝ) * m - d * v h * z| ≤ r) (i : H → Fin N) :
    ∃ m : ℤ, |freq M v i * z * d - m * (2 * π)| ≤ 1 := by
  choose m h using hb
  refine ⟨∑ j, ((i j).val : ℤ) * m j, ?_⟩
  let e (j : H) := ((i j).val : ℝ) * (d * v j * z - (M : ℝ) * m j)
  have he : |∑ j, e j| ≤ (Fintype.card H : ℝ) * (N * r) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : H, (N : ℝ) * r := by
        refine sum_le_sum fun j _ => ?_
        unfold e
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
        exact mul_le_mul (by exact_mod_cast (i j).isLt.le) (h j) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have hp : (0 : ℝ) < M := by positivity
  have eq : freq M v i * z * d - ((∑ j, ((i j).val : ℤ) * m j : ℤ) : ℝ) * (2 * π) =
      (∑ j, e j) * (2 * π) / M := by
    rw [eq_div_iff hp.ne']
    simp only [freq, Int.cast_sum, Int.cast_mul, Int.cast_natCast, sum_mul,
      ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold e
    field_simp
  rw [eq, abs_div, abs_mul, abs_of_pos hp, abs_of_pos two_pi_pos,
    div_le_iff₀ hp, one_mul]
  exact (mul_le_mul_of_nonneg_right he two_pi_pos.le).trans hs

/-- Uniform in every sufficiently large signed integer bin difference.
For a frequency cube of side N the modulus need only grow linearly in N. -/
theorem Table.small_box {R J I G : Type} [Fintype J] [Fintype I] [Fintype G]
    {a : R → J → ℝ} (t : Table a I H G) (hv : LinearIndependent ℚ t.v)
    (hn : 0 < N) (hm : 0 < M)
    (hs : (Fintype.card H : ℝ) * (N * (t.radius : ℝ)) * (2 * π) ≤ M) :
    ∃ L : ℕ, ∀ z : ℤ, (L : ℤ) < |z| →
      volume.real {d : Dilation | t.bad M z d} ≤ 8 / (N : ℝ) ^ Fintype.card H := by
  have : Nonempty (Fin N) := ⟨⟨0, hn⟩⟩
  obtain ⟨L,hL⟩ := coherent_bound _ (freq_injective (N := N) hv hm)
  refine ⟨L, fun z hz => ?_⟩
  have h := hL z hz _ (t.bad_measurable M z)
    (fun d hd i => close_phase hm hs (v := t.v) (d := d) (z := z) hd i)
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h

end Channel

#print axioms Channel.Table.small_box
