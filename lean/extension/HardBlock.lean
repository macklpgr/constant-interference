import GaussianKernel
import Book

/-! Realize finite codebooks and readers over the induced discrete channel
as a deterministic Gaussian block code with exactly the same error rates. -/

noncomputable section
namespace Channel
open MeasureTheory Finset
open scoped Classical

variable {I : Type} [Fintype I] {s r : I → ℕ} (w : Source s)
  {Y : I → Type} [∀ i, Fintype (Y i)]

def hardKernel (a : Gains s r) (q : ∀ i, (Fin (r i) → ℝ) → Y i)
    (hq : ∀ i z, MeasurableSet {y | q i y = z})
    (i : I) (x : w.Space) : Law (Y i) :=
  hardLaw (q i) (hq i) (w.signal a i true x)

variable (q : ∀ i, (Fin (r i) → ℝ) → Y i) (hq : ∀ i z, MeasurableSet {y | q i y = z})
    {n : ℕ} {M : I → ℕ} (hn : 0 < n) (hm : ∀ i, 0 < M i)
    (b : Books w n M) (d : Readers Y n M)

def hardBlock : Block s r where
  n := n
  pos := hn
  size := M
  active := hm
  enc i m t := w.send i (b i m t)
  dec i y := d i (readWord (q i) y)
  borel i m := post_borel _ (readWord_borel _ (hq i)) (d i) m

theorem hardBlock_wave (a : Gains s r) (i : I) (m : ∀ j, Fin (M j)) (t : Fin n) :
    slot ((hardBlock w q hq hn hm b d).wave a i m) t =
      w.signal a i true (fun j => b j (m j) t) := rfl

theorem hardBlock_err (a : Gains s r) (i : I) :
    (hardBlock w q hq hn hm b d).err a i = bookErr w (hardKernel w a q hq) b d i := by
  let c := hardBlock w q hq hn hm b d
  unfold Block.err averageError bookErr
  refine sum_congr rfl fun m _ => ?_
  have hw : c.prob.w m = ∏ j, (M j : ℝ)⁻¹ := by
    change (∏ j, (Fintype.card (Fin (M j)) : ℝ)⁻¹) = _
    simp only [Fintype.card_fin]
  refine congrArg₂ (· * ·) hw (congrArg (fun z => 1 - z) ?_)
  refine (chance_decode (q i) (hq i) (d i) (c.wave a i m) (m i)).trans ?_
  unfold Law.mass
  refine sum_congr ?_ (fun y _ => rfl)
  ext y
  simp

omit [Fintype I] in
theorem hardBlock_rate (i : I) :
    (hardBlock w q hq hn hm b d).rate i = Law.bits (M i) / n := rfl

theorem hardBlock_energy {P : ℝ}
    (hp : ∀ i u, ∑ l, (w.send i u l)^2 ≤ P) (i : I) :
    (hardBlock w q hq hn hm b d).energy i ≤ n * P := by
  let c := hardBlock w q hq hn hm b d
  have h (m : ∀ j, Fin (M j)) : ∑ t, ∑ l, (w.send i (b i (m i) t) l)^2 ≤ n * P := by
    refine (sum_le_sum (s := univ) (fun t _ => hp i (b i (m i) t))).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have bound (m : c.All) (_ : m ∈ univ) :
      c.prob.w m * (∑ t, ∑ l, (c.enc i (m i) t l)^2) ≤ c.prob.w m * (n * P) :=
    mul_le_mul_of_nonneg_left (h m) (c.prob.nonneg m)
  refine (sum_le_sum bound).trans_eq ?_
  rw [← sum_mul, c.prob.total, one_mul]

#print axioms hardBlock_wave
#print axioms hardBlock_err
#print axioms hardBlock_energy

end Channel
