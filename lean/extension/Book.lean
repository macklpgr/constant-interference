import Mixture

/-! Shared finite memoryless channel interface. -/
noncomputable section
namespace Channel
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {s : I → ℕ}

abbrev Books (w : Source s) (n : ℕ) (M : I → ℕ) :=
  ∀ i, Fin (M i) → Fin n → w.alphabet i

abbrev Readers (Y : I → Type) (n : ℕ) (M : I → ℕ) :=
  ∀ i, (Fin n → Y i) → Fin (M i)

/-- Average error with independent uniform message indices. -/
def bookErr (w : Source s) {Y : I → Type} [∀ i, Fintype (Y i)]
    (W : ∀ i, w.Space → Law (Y i)) {n : ℕ} {M : I → ℕ}
    (b : Books w n M) (d : Readers Y n M) (i : I) : ℝ :=
  ∑ m : ∀ j, Fin (M j), (∏ j, (M j : ℝ)⁻¹) *
    (1 - ∑ y : Fin n → Y i with d i y = m i,
      ∏ t, (W i (fun j => b j (m j) t)).w (y t))

def joint (w : Source s) {Y : Type} [Fintype Y]
    (V : w.Space → Law Y) : Law (w.Space × Y) where
  w z := w.law.w z.1 * (V z.1).w z.2
  nonneg z := mul_nonneg (w.law.nonneg _) ((V _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Law.total, mul_one]

/-- One user's mutual information in bits, after averaging the other users. -/
def info (w : Source s) {Y : I → Type} [∀ i, Fintype (Y i)]
    (W : ∀ i, w.Space → Law (Y i)) (i : I) : ℝ :=
  let P := joint w (W i)
  P.H (fun z => z.1 i) + P.H Prod.snd - P.H (fun z => (z.1 i,z.2))

end Channel
