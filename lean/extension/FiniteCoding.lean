import Ensemble

/-! One deterministic multi-user code with simultaneous per-user bounds.
The number of messages is rounded up. Only the number of competitors
appears in the false alarm bound, so the rounding costs no rate slack. -/

noncomputable section
open Finset Real
open scoped Classical

namespace Channel
namespace Coding

private def countWords (n : ℕ) (r : ℝ) : ℕ := ⌈exp (n*r)⌉₊

private lemma count_pos (n : ℕ) (r : ℝ) : 0 < countWords n r :=
  Nat.ceil_pos.mpr (exp_pos _)

private lemma achieved {n : ℕ} (hn : 0 < n) (R : ℝ) :
    R ≤ Law.bits (countWords n (R * log 2)) / n := by
  have h := log_le_log (exp_pos (n * (R * log 2))) (Nat.le_ceil _)
  rw [log_exp] at h
  unfold Law.bits countWords
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < n),le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  convert h using 1
  ring

private lemma competitors {n : ℕ} {r θ : ℝ} (hn : 0 < n) (hr : r < θ) :
    ((countWords n r - 1 : ℕ) : ℝ) / exp (n*θ) ≤ (1/(θ-r)) / n := by
  have hc : ((countWords n r - 1 : ℕ) : ℝ) ≤ exp (n*r) := by
    rw [Nat.cast_sub (show 1 ≤ countWords n r from count_pos n r), Nat.cast_one]
    have h : (countWords n r : ℝ) < exp (n*r)+1 := Nat.ceil_lt_add_one (exp_pos _).le
    linarith
  calc
    _ ≤ exp (n*r) / exp (n*θ) := div_le_div_of_nonneg_right hc (exp_pos _).le
    _ = 1/exp (n*(θ-r)) := by
      rw [← exp_sub, show (n:ℝ)*r-n*θ = -(n*(θ-r)) by ring, exp_neg, one_div]
    _ ≤ 1/((n:ℝ)*(θ-r)) := one_div_le_one_div_of_le
      (mul_pos (by positivity) (sub_pos.mpr hr)) (by linarith only [add_one_le_exp ((n:ℝ)*(θ-r))])
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]

variable {I : Type} [Fintype I] {s : I → ℕ} (w : Source s)
  {Y : I → Type} [∀ i, Fintype (Y i)] (W : ∀ i, w.Space → Law (Y i))

private theorem simultaneous {n : ℕ} {M : I → ℕ} (hM : ∀ i, 0 < M i)
    (θ : I → ℝ) {δ η : ℝ} (budget : Fintype.card I * δ < η)
    (per : ∀ i, avg (iid n (shelfLaw w M)) (fun x => bookCost w W hM θ x i) ≤ δ) :
    ∃ (b : Books w n M) (d : Readers Y n M), ∀ i, bookErr w W b d i ≤ η := by
  have h : avg (iid n (shelfLaw w M)) (fun x => ∑ i, bookCost w W hM θ x i) < η := by
    rw [avg_sum]
    refine lt_of_le_of_lt (sum_le_sum (fun i _ => per i)) ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact budget
  obtain ⟨x,hx⟩ := avg_lt_exists _ h
  refine ⟨books w x, readers w W hM θ x, fun i => ?_⟩
  exact (single_le_sum (f := bookCost w W hM θ x)
    (fun j _ => cost_nonneg w j W hM θ x) (mem_univ i)).trans hx.le

end Coding
open Coding
variable {I : Type} [Fintype I] {s : I → ℕ}

/-- Independent encoders can simultaneously attain all strict rates for
the single-user channels obtained by averaging the other users. A user
may instead have rate zero, including when its information is zero. -/
theorem finite_coding (w : Source s) {Y : I → Type} [∀ i, Fintype (Y i)]
    (W : ∀ i, w.Space → Law (Y i)) (R : I → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hr : ∀ i, R i = 0 ∨ R i < info w W i) (η : ℝ) (hη : 0 < η) (L : ℕ) :
    ∃ (n : ℕ) (M : I → ℕ) (b : Books w n M) (d : Readers Y n M),
      L ≤ n ∧ 0 < n ∧ (∀ i, 0 < M i) ∧
      ∀ i, bookErr w W b d i ≤ η ∧ R i ≤ Law.bits (M i)/n + η := by
  let δ := η / ((Fintype.card I : ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have budget : Fintype.card I * δ < η := by
    have h : δ * ((Fintype.card I : ℝ)+1) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  let r (i : I) := R i * log 2
  let μ (i : I) := mean w (W i) i
  let θ (i : I) := (r i + μ i)/2
  let C (i : I) := variance w (W i) i / (μ i - θ i)^2 + 1 / (θ i - r i)
  obtain ⟨B,hB⟩ := uniform_nat C
  obtain ⟨k,hk⟩ := exists_nat_gt ((B:ℝ)/δ)
  let n := k+L+1
  have hn : 0 < n := by unfold n; omega
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by unfold n; omega)
  have hC (i : I) : C i / n ≤ δ := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
    exact (hB i).trans (((div_lt_iff₀ hd).mp hk).le.trans
      (mul_le_mul_of_nonneg_right hnk hd.le))
  let M (i : I) := countWords n (r i)
  have hM (i : I) : 0 < M i := count_pos _ _
  have per (i : I) : avg (iid n (shelfLaw w M)) (fun x => bookCost w W hM θ x i) ≤ δ := by
    apply book_bound w i W hM θ hn hd.le
    rcases (hR i).eq_or_lt with hzero|hpos
    · left
      simp [M,countWords,r,← hzero]
    have hgap : r i < μ i := by
      unfold r μ
      rw [mean_info w i W]
      exact mul_lt_mul_of_pos_right ((hr i).resolve_left hpos.ne') (log_pos (by norm_num))
    have ht : r i < θ i := by unfold θ; linarith
    have hu : θ i < μ i := by unfold θ; linarith
    refine Or.inr ⟨hu, le_trans ?_ (hC i)⟩
    unfold C
    rw [add_div]
    exact add_le_add le_rfl (competitors hn ht)
  obtain ⟨b,d,err⟩ := simultaneous w W hM θ budget per
  exact ⟨n,M,b,d,by unfold n; omega,hn,hM,fun i =>
    ⟨err i, (achieved hn (R i)).trans (le_add_of_nonneg_right hη.le)⟩⟩

end Channel
#print axioms Channel.Coding.avg_mono
#print axioms Channel.Coding.avg_const
#print axioms Channel.Coding.avg_add
#print axioms Channel.Coding.avg_sub
#print axioms Channel.Coding.avg_scale
#print axioms Channel.Coding.avg_div
#print axioms Channel.Coding.avg_sum
#print axioms Channel.Coding.avg_comp
#print axioms Channel.Coding.avg_lt_exists
#print axioms Channel.Coding.iid_prod
#print axioms Channel.Coding.iid_pos
#print axioms Channel.Coding.mass_event
#print axioms Channel.Coding.input_mass
#print axioms Channel.Coding.ratio_nonneg
#print axioms Channel.Coding.ratio_pos
#print axioms Channel.Coding.mean_logs
#print axioms Channel.Coding.sent_pos
#print axioms Channel.Coding.avg_exchange
#print axioms Channel.Coding.local_bound
#print axioms Channel.Coding.trivial_message
#print axioms Channel.Coding.cost_identity
#print axioms Channel.Coding.cost_nonneg
#print axioms Channel.finite_coding
