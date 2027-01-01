import Likelihood

/-! A column of the random codebook contains one symbol for every user
and message, all independent. Only one message per user is transmitted. -/
noncomputable section
namespace Channel.Coding
open Finset Real
open scoped Classical
variable {I : Type} [Fintype I] {s : I → ℕ} {M : I → ℕ}
  (w : Source s)

abbrev Messages (M : I → ℕ) := ∀ i, Fin (M i)
abbrev Slot (M : I → ℕ) := Σ i, Fin (M i)
abbrev Shelf (M : I → ℕ) := ∀ l : Slot M, w.alphabet l.1
def shelfLaw (M : I → ℕ) : Law (Shelf w M) :=
  productLaw (fun l : Slot M => w.prob l.1)
def pick (m : Messages M) (b : Shelf w M) : w.Space := fun i => b ⟨i,m i⟩

variable (m : Messages M)

/-- The selected tuple has exactly the product source distribution. -/
theorem selected (x : w.Space) : (shelfLaw w M).mass (pick w m) x = w.law.w x := by
  let g (l : Slot M) (a : w.alphabet l.1) : ℝ :=
    if l.2 = m l.1 then (if a = x l.1 then 1 else 0) else 1
  have h (b : Shelf w M) : (if pick w m b = x then (1:ℝ) else 0) = ∏ l, g l (b l) := by
    by_cases he : pick w m b = x
    · rw [ite_eq_left he]
      symm
      apply prod_eq_one
      rintro ⟨i,j⟩ _
      by_cases hj : j = m i
      · subst j
        have hx : b ⟨i,m i⟩ = x i := congrFun he i
        simp [g,hx]
      simp [g,hj]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    symm
    apply prod_eq_zero (mem_univ (⟨i,m i⟩ : Slot M))
    change b ⟨i,m i⟩ ≠ x i at hi
    simp [g,hi]
  rw [mass_event]
  trans avg (shelfLaw w M) (fun b => ∏ l, g l (b l))
  · apply sum_congr rfl
    intro b _
    dsimp only
    rw [← h b]
    by_cases hb : pick w m b = x <;> simp [hb]
  simp only [avg,shelfLaw,productLaw,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l : Slot M => fun a => (w.prob l.1).w a * g l a),
    Fintype.prod_sigma]
  apply prod_congr rfl
  intro i _
  rw [prod_eq_single (m i)]
  · simp [g,mul_ite]
  · intro j _ hj
    simp [g,hj,Law.total]
  simp

variable {Y : Type} [Fintype Y] (V : w.Space → Law Y)
abbrev Trial (w : Source s) (M : I → ℕ) (Y : Type) := Shelf w M × Y
def trial : Law (Trial w M Y) where
  w z := (shelfLaw w M).w z.1 * (V (pick w m z.1)).w z.2
  nonneg _ := mul_nonneg ((shelfLaw _ _).nonneg _) ((V _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Law.total,mul_one]

def sent (z : Trial w M Y) := (pick w m z.1,z.2)

theorem on_sent (f : w.Space × Y → ℝ) :
    avg (trial w m V) (fun z => f (sent w m z)) = avg (joint w V) f := by
  let F (x : w.Space) := ∑ y, (V x).w y * f (x,y)
  calc
    _ = avg (shelfLaw w M) (fun b => F (pick w m b)) := by
      unfold avg
      rw [Fintype.sum_prod_type]
      simp only [trial, sent, F, mul_sum, mul_assoc]
    _ = _ := by
      rw [avg_comp]
      unfold avg
      rw [Fintype.sum_prod_type]
      simp only [F,selected,joint,mul_sum,mul_assoc]

lemma sent_pos (z : Trial w M Y) (h : 0 < (trial w m V).w z) :
    0 < (joint w V).w (sent w m z) := by
  have h₁ := pos_of_mul_pos_left h ((V _).nonneg _)
  have h₂ := pos_of_mul_pos_right h ((shelfLaw _ _).nonneg _)
  have t := h₁.trans_le ((shelfLaw w M).mass_ge (pick w m) z.1)
  rw [selected] at t
  exact mul_pos t h₂

variable (i : I)

def test (j : Fin (M i)) (z : Trial w M Y) := ratio w V i (z.1 ⟨i,j⟩) z.2

/-- A competing codeword of the same user is independent of the observed
output. The other transmitted words need not be decoded or revealed. -/
theorem unrelated (j : Fin (M i)) (hj : j ≠ m i) :
    avg (trial w m V) (test w V i j) ≤ 1 := by
  let l : Slot M := ⟨i,j⟩
  let p (k : Slot M) := w.prob k.1
  let g (y : Y) (b : Shelf w M) := (V (pick w m b)).w y
  have far (k : I) : (⟨k,m k⟩ : Slot M) ≠ l := by
    intro e
    have ek : k = i := congrArg Sigma.fst e
    subst k
    exact hj (by simpa [l] using e.symm)
  have split (y : Y) : ∑ b, (shelfLaw w M).w b *
      (ratio w V i (b l) y * g y b) =
      avg (w.prob i) (fun a => ratio w V i a y) * avg (shelfLaw w M) (g y) := by
    have e := productLaw_split p l (fun a => ratio w V i a y) (g y) (by
      intro b c h
      have hbc : pick w m b = pick w m c := funext fun k => h _ (far k)
      unfold g
      rw [hbc])
    dsimp only at e
    rw [productLaw_marginal p l (fun a => ratio w V i a y)] at e
    exact e
  calc
    _ = ∑ y, ∑ b, (shelfLaw w M).w b * (ratio w V i (b l) y * g y b) := by
      unfold avg
      rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro b _
      simp only [trial,test,l,g]
      ring
    _ ≤ ∑ y, avg (shelfLaw w M) (g y) := by
      apply sum_le_sum
      intro y _
      rw [split]
      exact mul_le_of_le_one_left (sum_nonneg fun b _ =>
        mul_nonneg ((shelfLaw w M).nonneg b) ((V _).nonneg y)) (ratio_normalized w V i y)
    _ = 1 := by
      unfold avg
      rw [sum_comm]
      simp only [g,← mul_sum,Law.total,mul_one]

end Channel.Coding
#print axioms Channel.Coding.selected
#print axioms Channel.Coding.on_sent
#print axioms Channel.Coding.unrelated
