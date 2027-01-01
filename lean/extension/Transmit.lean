import RegionLimit
import WordGain
import Spacing
import Reception
import HardBlock

/-! A single transmission gives all receivers reliable finite estimates. -/
noncomputable section
open scoped Classical Topology
open Finset Filter Metric MeasureTheory
namespace Channel.Source

variable {I : Type} [Fintype I] {s r : I → ℕ}
variable (w : Source s) (a : Gains s r) {k : ℕ}

lemma inhabitedSpace : Nonempty w.Space := by
  by_contra! h
  have : (0:ℝ) = 1 := by simpa using w.law.total
  exact zero_ne_one this

abbrev packed (t : Fin k → ℝ) := w.words k (w.transmit t)
def payload (t : Fin k → ℝ) (i : I) := w.noiselessWords a k (w.transmit t) i

def token (t : Fin k → ℝ) (i : I) (x : (w.packed t).Space) : (w.packed t).Space :=
  let _ : Nonempty (w.words k (w.transmit t)).Space := (w.words k (w.transmit t)).inhabitedSpace
  Function.invFun (w.payload a t i) (w.payload a t i x)

lemma token_eq (t : Fin k → ℝ) (i : I) (x y : (w.packed t).Space) :
    w.token a t i x = w.token a t i y ↔ w.payload a t i x = w.payload a t i y := by
  let _ : Nonempty (w.words k (w.transmit t)).Space := (w.words k (w.transmit t)).inhabitedSpace
  have h (z : (w.packed t).Space) :
      w.payload a t i (w.token a t i z) = w.payload a t i z :=
    Function.invFun_eq ⟨z,rfl⟩
  constructor
  · intro e
    exact (h x).symm.trans ((congrArg (w.payload a t i) e).trans (h y))
  exact fun e => congrArg (Function.invFun (w.payload a t i)) e

lemma token_gain (t : Fin k → ℝ) (i : I) :
    let p := (w.packed t).law
    let u := w.token a t i
    p.H (fun x => x i) + p.H u - p.H (fun x => (x i,u x)) = k * w.gain a i := by
  intro p u
  have z : p.H u = p.H (w.payload a t i) := p.H_eq (w.token_eq a t i)
  have j : p.H (fun x => (x i,u x)) = p.H (fun x => (x i,w.payload a t i x)) := by
    apply p.H_eq
    intro x y
    simp only [Prod.mk.injEq,u,w.token_eq]
  rw [z,j]
  exact w.wordGain a k (w.transmit t) i

lemma superposition (t : Fin k → ℝ) (i : I) (x : (w.packed t).Space) (l : Fin (r i)) :
    (w.packed t).signal a i true x l =
      dot t (w.word a ⟨i,l⟩ (w.transpose k (w.transmit t) x)) := by
  simp only [packed,signal,observed,forms,rows,true_or,ite_true,array,words,transmit,dot,
    word,scalar,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  exact mul_left_comm _ _ _

lemma identify (t : Fin k → ℝ) (G : (Fin k → w.Space) → Prop) (L : ℝ)
    (sep : ∀ x y, G x → G y → ∀ l, w.word a l x ≠ w.word a l y →
        2*L < |dot t (w.word a l x) - dot t (w.word a l y)|) (i : I) :
    ∃ q : (Fin (r i) → ℝ) → (w.packed t).Space, (∀ z, MeasurableSet {y | q y = z}) ∧
      ∀ x, G (w.transpose k (w.transmit t) x) →
        closedBall ((w.packed t).signal a i true x) L ⊆ {y | q y = w.token a t i x} := by
  let _ : Nonempty (w.words k (w.transmit t)).Space := (w.words k (w.transmit t)).inhabitedSpace
  apply readout _ _ (fun x => G (w.transpose k (w.transmit t) x)) L
  intro x y hx hy he
  apply (w.token_eq a t i x y).mpr
  funext j l
  have eq : w.word a ⟨i,l⟩ (w.transpose k (w.transmit t) x) =
      w.word a ⟨i,l⟩ (w.transpose k (w.transmit t) y) := by
    by_contra h
    apply (not_lt_of_ge _ (sep _ _ hx hy ⟨i,l⟩ h))
    rw [← superposition,← superposition,← Real.dist_eq]
    exact (dist_le_pi_dist _ _ l).trans he
  simpa only [payload,noiselessWords,signal,observed,dot,forms,rows,true_or,ite_true,word,scalar]
    using congrFun eq j

def decisionError (t : Fin k → ℝ) (i : I)
    (q : (Fin (r i) → ℝ) → (w.packed t).Space) (hq : ∀ z, MeasurableSet {y | q y = z}) :=
  ∑ x, (w.packed t).law.w x *
    (1 - (hardLaw q hq ((w.packed t).signal a i true x)).w (w.token a t i x))

lemma estimate (t : Fin k → ℝ) (G : (Fin k → w.Space) → Prop) (L η : ℝ)
    (he : 0 < η) (hg : (∑ x, (w.law.iid k).w x * hit (¬G x)) ≤ η)
    (sep : ∀ x y, G x → G y → ∀ l, w.word a l x ≠ w.word a l y →
      2*L < |dot t (w.word a l x) - dot t (w.word a l y)|)
    (i : I) (tail : ∀ u : Fin (r i) → ℝ, 1 - η ≤ chance 1 u (closedBall u L)) :
    ∃ q hq, w.decisionError a t i q hq ≤ η + η := by
  obtain ⟨q,hq,h⟩ := w.identify a t G L sep i
  let p := (w.packed t).law
  let T := w.transpose k (w.transmit t)
  refine ⟨q,hq,?_⟩
  calc
    _ ≤ ∑ x, p.w x * (η + hit (¬G (T x))) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (p.nonneg x)
      by_cases hx : G (T x)
      · have u := h x hx
        have l := setIntegral_mono_set
          (density_integrable (v:=1) (by norm_num) ((w.packed t).signal a i true x)).integrableOn
          (Filter.Eventually.of_forall (density_pos _ _)) (Filter.Eventually.of_forall u)
        rw [hit,ite_eq_right (not_not.mpr hx),add_zero,sub_le_comm]
        exact (tail _).trans l
      simp only [hit,ite_eq_left hx]
      linarith [(hardLaw q hq ((w.packed t).signal a i true x)).nonneg (w.token a t i x)]
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul,p.total,one_mul]
      apply add_le_add le_rfl
      exact (w.transpose_sum k (w.transmit t) (fun y => hit (¬G y))).trans_le hg

theorem reliable_decisions {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∃ (t : Fin k → ℝ)
      (q : ∀ i, (Fin (r i) → ℝ) → (w.packed t).Space)
      (hq : ∀ i z, MeasurableSet {y | q i y = z}),
      (∀ i m, ∑ j, ((w.packed t).send i m j)^2 ≤ sparsePower (w.peak a) δ k) ∧
      ∀ i, w.decisionError a t i (q i) (hq i) ≤ η := by
  have h := half_pos he
  obtain ⟨L,_hl,hu⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => gaussian_tight (Fin (r i)) h)).exists
  filter_upwards [w.spaced a (L:=L) hd h] with k hk
  obtain ⟨t,G,hp,hg,sep⟩ := hk
  choose q hq hs using (fun i => w.estimate a t G L _ h hg sep i (hu i))
  refine ⟨t,q,hq,fun i m => ?_,fun i => (hs i).trans_eq (add_halves _)⟩
  have z : sparsePower (w.peak a) δ k = ((2:ℝ)^((k:ℝ)*(w.peak a+2*δ)))^2 := by
    rw [sparsePower,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [z]
  exact hp i m

#print axioms token_gain
#print axioms reliable_decisions

end Channel.Source
