import CodingAverage

/-! Likelihood-ratio testing on the finite one-use law. The likelihood is
zero off support. No full-support hypothesis or finite log cutoff is used. -/
noncomputable section
namespace Channel.Coding
open Finset Real
open scoped Classical
variable {I : Type} [Fintype I] {s : I → ℕ} {Y : Type} [Fintype Y]
  (w : Source s) (V : w.Space → Law Y) (i : I)

def input (z : w.Space × Y) := z.1 i
def pair (z : w.Space × Y) := (z.1 i,z.2)
def ratio (a : w.alphabet i) (y : Y) : ℝ :=
  (joint w V).mass (pair w i) (a,y) /
    ((w.prob i).w a * (joint w V).mass Prod.snd y)
def score (z : w.Space × Y) : ℝ := log (ratio w V i (z.1 i) z.2)
def mean := avg (joint w V) (score w V i)
def variance := avg (joint w V) (fun z => (score w V i z - mean w V i)^2)

omit [Fintype Y] in
lemma mass_event {A B : Type} [Fintype A] (P : Law A) (f : A → B) (y : B) :
    P.mass f y = avg P (fun x => if f x = y then 1 else 0) := by
  simp [Law.mass,avg,sum_filter]

lemma input_mass (a : w.alphabet i) :
    (joint w V).mass (input w i) a = (w.prob i).w a := by
  rw [mass_event]
  calc
    _ = ∑ x, w.law.w x * (if x i = a then 1 else 0) := by
      unfold avg
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => by
        by_cases h : x i = a <;> simp [joint,input,h,← mul_sum,Law.total]
    _ = _ := by
      rw [show w.law = productLaw w.prob from rfl,
        productLaw_marginal w.prob i (fun b => if b = a then 1 else 0)]
      simp [mul_ite]

private lemma pair_sum (y : Y) :
    ∑ a, (joint w V).mass (pair w i) (a,y) = (joint w V).mass Prod.snd y := by
  simp only [Law.mass,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases h : z.2 = y <;> simp [pair,h]

lemma ratio_nonneg (a : w.alphabet i) (y : Y) : 0 ≤ ratio w V i a y :=
  div_nonneg (sum_nonneg fun _ _ => (joint w V).nonneg _)
    (mul_nonneg ((w.prob i).nonneg _) (sum_nonneg fun _ _ => (joint w V).nonneg _))

/-- The expected likelihood against an unrelated symbol is at most one,
including at outputs of probability zero. -/
theorem ratio_normalized (y : Y) :
    avg (w.prob i) (fun a => ratio w V i a y) ≤ 1 := by
  let p := (joint w V).mass Prod.snd y
  have pn : 0 ≤ p := sum_nonneg fun _ _ => (joint w V).nonneg _
  rcases pn.eq_or_lt with h|h
  · simp [ratio,avg,← show 0 = (joint w V).mass Prod.snd y from h]
  calc
    _ ≤ ∑ a, (joint w V).mass (pair w i) (a,y) / p := by
      apply sum_le_sum
      intro a _
      rcases ((w.prob i).nonneg a).eq_or_lt with ha|ha
      · rw [← ha,zero_mul]
        exact div_nonneg (sum_nonneg fun _ _ => (joint w V).nonneg _) h.le
      change (w.prob i).w a * ((joint w V).mass (pair w i) (a,y) / ((w.prob i).w a * p)) ≤ _
      field_simp
      exact le_rfl
    _ = 1 := by
      simp only [div_eq_mul_inv,← sum_mul,pair_sum]
      exact mul_inv_cancel₀ h.ne'

lemma ratio_pos {z : w.Space × Y} (hz : 0 < (joint w V).w z) :
    0 < ratio w V i (z.1 i) z.2 := by
  have hx := hz.trans_le ((joint w V).mass_ge (input w i) z)
  rw [input_mass] at hx
  exact div_pos (hz.trans_le ((joint w V).mass_ge (pair w i) z))
    (mul_pos hx (hz.trans_le ((joint w V).mass_ge Prod.snd z)))

lemma mean_logs :
    mean w V i =
    avg (joint w V) (fun z => log ((joint w V).mass (pair w i) (pair w i z))) -
    (avg (joint w V) (fun z => log ((joint w V).mass (input w i) (input w i z))) +
      avg (joint w V) (fun z => log ((joint w V).mass Prod.snd z.2))) := by
  rw [← avg_add, ← avg_sub]
  apply sum_congr rfl
  intro z _
  rcases ((joint w V).nonneg z).eq_or_lt with hz|hz
  · simp only [← hz,zero_mul]
  have hx := hz.trans_le ((joint w V).mass_ge (input w i) z)
  have hy := hz.trans_le ((joint w V).mass_ge Prod.snd z)
  have hu := hz.trans_le ((joint w V).mass_ge (pair w i) z)
  rw [score,ratio,← input_mass w V i]
  simp only [input,pair] at hu hx ⊢
  rw [log_div hu.ne' (mul_pos hx hy).ne',log_mul hx.ne' hy.ne']

theorem mean_info {Z : I → Type} [∀ j, Fintype (Z j)]
    (W : ∀ j, w.Space → Law (Z j)) :
    mean w (W i) i = info w W i * log 2 := by
  rw [mean_logs]
  unfold info Law.H avg pair input
  have h : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  field_simp
  ring

end Channel.Coding

#print axioms Channel.Coding.ratio_normalized
#print axioms Channel.Coding.mean_info
