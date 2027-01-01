import Transmit

/-! Reduction of the Hausdorff limit to the finite channel coding and
finite error-entropy inequalities. -/
noncomputable section
open scoped Classical Topology
open Filter
namespace Channel
variable {I : Type} [Fintype I] {s r : I → ℕ}

def DiscreteCoding (s : I → ℕ) : Prop :=
  ∀ (w : Source s) {Y : I → Type} [∀ i, Fintype (Y i)] (W : ∀ i, w.Space → Law (Y i))
    (R : I → ℝ), (∀ i, 0 ≤ R i) → (∀ i, R i = 0 ∨ R i < info w W i) →
    ∀ η : ℝ, 0 < η → ∀ L : ℕ, ∃ (n : ℕ) (M : I → ℕ) (b : Books w n M) (d : Readers Y n M),
      L ≤ n ∧ 0 < n ∧ (∀ i, 0 < M i) ∧
      ∀ i, bookErr w W b d i ≤ η ∧ R i ≤ Law.bits (M i)/n + η

def DiscreteFano (s : I → ℕ) : Prop :=
  ∀ (w : Source s) (W : ∀ _i : I, w.Space → Law w.Space) (i : I) (u : w.Space → w.Space),
    w.law.H (fun x => x i) + w.law.H u - w.law.H (fun x => (x i,u x)) ≤
      info w W i + 1 + (∑ x, w.law.w x * (1 - (W i x).w (u x))) * Law.bits (Fintype.card w.Space)

theorem finite_to_capacity (book : DiscreteCoding s)
    (a : Gains s r) (w : Source s) {Y : I → Type} [∀ i, Fintype (Y i)]
    (q : ∀ i, (Fin (r i) → ℝ) → Y i) (hq : ∀ i z, MeasurableSet {y | q i y = z})
    {P : ℝ} (hp : ∀ i u, ∑ l, (w.send i u l)^2 ≤ P)
    (R : I → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hi : ∀ i, R i = 0 ∨ R i < info w (hardKernel w a q hq) i) :
    R ∈ capacity a P := by
  refine ⟨hR,fun η hη L => ?_⟩
  obtain ⟨n,M,b,d,hl,hn,hm,u⟩ := book w _ R hR hi η hη L
  refine ⟨hardBlock w q hq hn hm b d,hl,fun i =>
    ⟨hardBlock_energy w q hq hn hm b d hp i,?_,(u i).2⟩⟩
  rw [hardBlock_err]
  exact (u i).1

lemma word_size (w : Source s) {k : ℕ} (t : Fin k → ℝ) :
    Law.bits (Fintype.card (w.packed t).Space) = k * Law.bits (Fintype.card w.Space) := by
  rw [Fintype.card_congr (w.transpose k (w.transmit t)),Fintype.card_fun,Fintype.card_fin]
  rw [Law.bits,Law.bits,Nat.cast_pow,Real.log_pow,mul_div_assoc]

theorem sparse_from_finite (a : Gains s r) (book : DiscreteCoding s)
    (fano : DiscreteFano s) : SparseCodes a := by
  intro w hd δ hδ
  let _ := w.inhabitedSpace
  let B := Law.bits (Fintype.card w.Space)
  have hb : 0 ≤ B := div_nonneg
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := w.Space)))
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  let η := δ / (2*(B+1))
  have hη : 0 < η := by unfold η; positivity
  have hsmall : η * B ≤ δ/2 := by
    have h : η * (2 * (B+1)) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [w.reliable_decisions a hδ hη,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/δ))] with k h hlarge
  obtain ⟨t,q,hq,hp,he⟩ := h
  let R := fun i => max 0 ((k:ℝ) * (w.gain a i - δ))
  let W := hardKernel (w.packed t) a q hq
  refine ⟨R,finite_to_capacity book a (w.packed t) q hq hp R
    (fun i => le_max_left _ _) ?_, fun i => le_max_right _ _⟩
  intro i
  rcases le_total ((k:ℝ)*(w.gain a i - δ)) 0 with hl|hl
  · exact Or.inl (max_eq_left hl)
  right
  rw [show R i = _ from max_eq_right hl]
  have hf := fano (w.packed t) W i (w.token a t i)
  have hw : (k:ℝ) * w.gain a i ≤ info (w.packed t) W i + 1 +
      w.decisionError a t i (q i) (hq i) * (k * B) := by
    rw [← w.token_gain a t i]
    rw [word_size] at hf
    exact hf
  have lim := (div_lt_iff₀ hδ).mp hlarge
  have e := mul_le_mul_of_nonneg_right (he i) (show 0 ≤ k * B by positivity)
  have z := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) k)
  change _ < info (w.packed t) W i
  linarith only [hw,lim,e,z]

theorem limit_from_finite (a : Gains s r) (book : DiscreteCoding s) (fano : DiscreteFano s) :
    Tendsto (fun P => Metric.hausdorffDist (normalized a P) (region a)) atTop (𝓝 0) :=
  hausdorff (sparse_from_finite a book fano)

#print axioms finite_to_capacity
#print axioms sparse_from_finite
#print axioms limit_from_finite
end Channel
