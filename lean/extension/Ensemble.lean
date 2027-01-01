import Shelves
import CodingThreshold

/-! The one-use law determines the expected error of the random
multi-user code. The competing likelihoods are averaged against the same
joint law of the transmitted symbols and each receiver's observation. -/
noncomputable section
namespace Channel.Coding
open Finset Real
open scoped Classical
variable {I : Type} [Fintype I] {s M : I → ℕ} {n : ℕ}
  (w : Source s)

abbrev Draw (w : Source s) (M : I → ℕ) (n : ℕ) := Fin n → Shelf w M

def books (x : Draw w M n) : Books w n M :=
  fun i j t => (x t) ⟨i,j⟩

def messageLaw (hM : ∀ i, 0 < M i) : Law (Messages M) where
  w _ := ∏ i, (M i : ℝ)⁻¹
  nonneg _ := prod_nonneg fun _ _ => by positivity
  total := by
    rw [← Fintype.prod_sum (fun i => fun _ : Fin (M i) => ((M i : ℝ)⁻¹))]
    apply prod_eq_one
    intro i _
    simp [Nat.ne_of_gt (hM i)]

theorem avg_exchange {A B : Type} [Fintype A] [Fintype B]
    (P : Law A) (Q : Law B) (f : A → B → ℝ) :
    avg P (fun x => avg Q (f x)) = avg Q (fun y => avg P (fun x => f x y)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma success_complement {A : Type} [Fintype A] {k : ℕ}
    (P : Law A) (d : A → Fin k) (m : Fin k) :
    1 - ∑ y with d y = m, P.w y = avg P (fun y => miss m (d y)) := by
  rw [← P.total,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : d y = m <;> simp [miss,h]

variable {Z : Type} [Fintype Z] (V : w.Space → Law Z) (i : I)

def reader (hM : 0 < M i) (θ : ℝ) (x : Draw w M n) (y : Fin n → Z) :=
  winner hM (exp (n*θ)) (fun j => ∏ t, ratio w V i ((x t) ⟨i,j⟩) (y t))

def localErr (hM : 0 < M i) (θ : ℝ) (x : Draw w M n) (m : Messages M) :=
  avg (productLaw (fun t => V (pick w m (x t)))) (fun y => miss (m i) (reader w V i hM θ x y))

/-- For every fixed message tuple, the conditional channel output together
with the whole book has a product law over time. -/
theorem ensemble_law (hM : 0 < M i) (θ : ℝ) (m : Messages M) (n : ℕ) :
    avg (iid n (shelfLaw w M)) (fun x => localErr w V i hM θ x m) =
    avg (iid n (trial w m V)) (failure hM (m i) (test w V i) θ) := by
  exact (iid_pairs (shelfLaw w M) (fun b => V (pick w m b)) (trial w m V)
    (fun _ => rfl) n (fun x y => miss (m i) (reader w V i hM θ x y))).symm

def chargeRate (N n : ℕ) (θ : ℝ) :=
  (variance w V i / (mean w V i - θ)^2) / n +
    ((N-1 : ℕ) : ℝ) / exp (n*θ)

lemma local_bound (hM : 0 < M i) (θ : ℝ) (m : Messages M) (hn : 0 < n)
    (gap : θ < mean w V i) :
    avg (iid n (shelfLaw w M)) (fun x => localErr w V i hM θ x m) ≤
      chargeRate w V i (M i) n θ := by
  rw [ensemble_law]
  have ht (z : Trial w M Z) (h : 0 < (trial w m V).w z) : 0 < test w V i (m i) z :=
    ratio_pos w V i (z := sent w m z) (sent_pos w m V z h)
  have hm : avg (trial w m V) (fun z => log (test w V i (m i) z)) = mean w V i :=
    on_sent w m V (score w V i)
  have hv : avg (trial w m V) (fun z => (log (test w V i (m i) z) - mean w V i)^2) =
      variance w V i := on_sent w m V (fun z => (score w V i z - mean w V i)^2)
  have h := threshold_bound (trial w m V) hM (m i) (test w V i)
    (fun j z => ratio_nonneg w V i (z.1 ⟨i,j⟩) z.2) ht (unrelated w m V i) hm gap hn
  rw [hv] at h
  exact h

lemma trivial_message (hM : 0 < M i) (θ : ℝ) (x : Draw w M n) (m : Messages M)
    (h : M i = 1) : localErr w V i hM θ x m = 0 := by
  have e (y : Fin n → Z) : reader w V i hM θ x y = m i := by
    apply Fin.ext
    have h₁ := (reader w V i hM θ x y).isLt
    have h₂ := (m i).isLt
    omega
  simp [localErr,miss,e,avg_const]

variable {Y : I → Type} [∀ i, Fintype (Y i)] (W : ∀ i, w.Space → Law (Y i))

def readers (hM : ∀ j, 0 < M j) (θ : I → ℝ) (x : Draw w M n) : Readers Y n M :=
  fun j => reader w (W j) j (hM j) (θ j) x

def bookCost (hM : ∀ j, 0 < M j) (θ : I → ℝ) (x : Draw w M n) (j : I) :=
  bookErr w W (books w x) (readers w W hM θ x) j

theorem cost_identity (hM : ∀ j, 0 < M j) (θ : I → ℝ) (x : Draw w M n) :
    bookCost w W hM θ x i =
      avg (messageLaw hM) (localErr w (W i) i (hM i) (θ i) x) := by
  apply sum_congr rfl
  intro m _
  exact congrArg ((∏ j, (M j : ℝ)⁻¹) * ·)
    (success_complement (productLaw (fun t => W i (pick w m (x t))))
      (reader w (W i) i (hM i) (θ i) x) (m i))

lemma cost_nonneg (hM : ∀ j, 0 < M j) (θ : I → ℝ) (x : Draw w M n) :
    0 ≤ bookCost w W hM θ x i := by
  rw [cost_identity]
  exact sum_nonneg fun m _ => mul_nonneg ((messageLaw hM).nonneg m)
    (sum_nonneg fun y _ => mul_nonneg
      ((productLaw (fun t => W i (pick w m (x t)))).nonneg y)
      (by simp only [miss]; split <;> norm_num))

/-- A uniform deterministic bound on the ensemble mean, including users
with only one message. Their sole word is drawn randomly and held fixed. -/
theorem book_bound (hM : ∀ j, 0 < M j) (θ : I → ℝ) (hn : 0 < n) {δ : ℝ} (hd : 0 ≤ δ)
    (ok : M i = 1 ∨ (θ i < mean w (W i) i ∧ chargeRate w (W i) i (M i) n (θ i) ≤ δ)) :
    avg (iid n (shelfLaw w M)) (fun x => bookCost w W hM θ x i) ≤ δ := by
  simp only [cost_identity]
  rw [avg_exchange]
  refine le_trans (b := avg (messageLaw hM) (fun _ => δ)) ?_ (avg_const _ _).le
  apply avg_mono
  intro m _
  rcases ok with h|⟨hg,hr⟩
  · simp only [trivial_message w (W i) i (hM i) (θ i) _ m h,avg_const]
    exact hd
  exact (local_bound w (W i) i (hM i) (θ i) m hn hg).trans hr

end Channel.Coding
#print axioms Channel.Coding.ensemble_law
#print axioms Channel.Coding.book_bound
