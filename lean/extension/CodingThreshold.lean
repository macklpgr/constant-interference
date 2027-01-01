import CodingAverage

/-! A memoryless threshold decoder. A missed true word is charged to
the squared deviation of its log score. A false positive is charged to
the competing word's nonnegative likelihood ratio. -/
noncomputable section
namespace Channel.Coding
open Finset Real
open scoped Classical
variable {N n : ℕ} {Ω : Type} [Fintype Ω]

def winner (hN : 0 < N) (c : ℝ) (r : Fin N → ℝ) : Fin N :=
  if h : ∃ j, c ≤ r j then h.choose else ⟨0,hN⟩

def miss (m : Fin N) (d : Fin N) : ℝ := if d = m then 0 else 1

private lemma charge (hN : 0 < N) (m : Fin N) {c : ℝ} (hc : 0 < c)
    (r : Fin N → ℝ) (h : ∀ j, 0 ≤ r j)
    {cost : ℝ} (hp : 0 ≤ cost) (hm : r m < c → 1 ≤ cost) :
    miss m (winner hN c r) ≤ cost + ∑ j ∈ univ.erase m, r j / c := by
  have hq : ∀ j ∈ univ.erase m, 0 ≤ r j / c := fun j _ => div_nonneg (h j) hc.le
  unfold miss
  split
  · exact add_nonneg hp (sum_nonneg hq)
  rename_i hd
  rcases lt_or_ge (r m) c with hlt|hle
  · exact (hm hlt).trans (le_add_of_nonneg_right (sum_nonneg hq))
  let d := winner hN c r
  have good : c ≤ r d := by
    have he : ∃ j, c ≤ r j := ⟨m,hle⟩
    rw [show d = he.choose by simp [d,winner,he]]
    exact he.choose_spec
  exact ((one_le_div hc).mpr good).trans ((single_le_sum hq
    (mem_erase.mpr ⟨hd,mem_univ d⟩)).trans (le_add_of_nonneg_left hp))

def wordScores (u : Fin N → Ω → ℝ) (z : Fin n → Ω) (j : Fin N) :=
  ∏ t, u j (z t)

def failure (hN : 0 < N) (m : Fin N) (u : Fin N → Ω → ℝ) (θ : ℝ) (z : Fin n → Ω) :=
  miss m (winner hN (exp (n*θ)) (wordScores u z))

private lemma miss_cost {μ θ : ℝ} (lt : θ < μ) (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (h : (∏ i, a i) < exp (n*θ)) :
    1 ≤ (∑ i, (log (a i) - μ))^2 / ((n : ℝ)*(μ-θ))^2 := by
  have hlog := log_lt_log (prod_pos (fun i _ => ha i)) h
  rw [log_prod (fun i _ => (ha i).ne'), log_exp] at hlog
  have hd : 0 < (n:ℝ) * (μ-θ) := mul_pos (by positivity) (sub_pos.mpr lt)
  rw [one_le_div (sq_pos_of_pos hd),sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have he : (n:ℝ)*(μ-θ) ≤ -(∑ i, log (a i) - n*μ) := by linarith
  simpa only [neg_sq] using pow_le_pow_left₀ hd.le he 2

/-- An ensemble estimate. Only the true score is required to have
positive likelihood on support. Competitors can have zero likelihood. -/
theorem threshold_bound (P : Law Ω) (hN : 0 < N) (m : Fin N) (u : Fin N → Ω → ℝ)
    (hu : ∀ j x, 0 ≤ u j x) (ht : ∀ x, 0 < P.w x → 0 < u m x)
    (hc : ∀ j, j ≠ m → avg P (u j) ≤ 1)
    {μ θ : ℝ} (hm : avg P (fun x => log (u m x)) = μ) (gap : θ < μ)
    {n : ℕ} (hn : 0 < n) :
    avg (iid n P) (failure hN m u θ) ≤
      (avg P (fun x => (log (u m x) - μ)^2) / (μ-θ)^2) / n +
        ((N-1 : ℕ) : ℝ) / exp (n*θ) := by
  let f (x : Ω) := log (u m x) - μ
  let c := exp (n*θ)
  have hf : avg P f = 0 := by
    unfold f
    rw [avg_sub,hm,avg_const,sub_self]
  let B (z : Fin n → Ω) := (∑ t, f (z t))^2 / ((n : ℝ)*(μ-θ))^2
  let D (z : Fin n → Ω) (j : Fin N) := wordScores u z j / c
  calc
    _ ≤ avg (iid n P) (fun z => B z + ∑ j ∈ univ.erase m, D z j) := by
      refine avg_mono _ (fun z hz => ?_)
      exact charge hN m (exp_pos _) (wordScores u z)
        (fun j => prod_nonneg (fun t _ => hu j _))
        (div_nonneg (sq_nonneg _) (sq_nonneg _))
        (miss_cost gap hn (fun t => u m (z t)) (fun t => ht _ (iid_pos hz t)))
    _ ≤ _ := by
      rw [avg_add,avg_sum]
      apply add_le_add
      · unfold B
        rw [avg_div,iid_variance P f hf]
        change _ ≤ avg P (fun x => (f x)^2) / (μ-θ)^2 / n
        have hp : 0 < μ - θ := sub_pos.mpr gap
        exact le_of_eq (by field_simp)
      calc
        _ ≤ ∑ _j ∈ univ.erase m, (1:ℝ)/c := by
          apply sum_le_sum
          intro j hj
          unfold D wordScores
          rw [avg_div,iid_prod]
          have hp : 0 ≤ avg P (u j) := sum_nonneg fun x _ =>
            mul_nonneg (P.nonneg x) (hu j x)
          exact div_le_div_of_nonneg_right
            (pow_le_one₀ hp (hc j (mem_erase.mp hj).1)) (exp_pos _).le
        _ = _ := by
          rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul]
          unfold c
          ring

end Channel.Coding
#print axioms Channel.Coding.threshold_bound
