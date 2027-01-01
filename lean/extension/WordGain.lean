import Typical

/-! Entropy of an entire noiseless word and its information about a user's input. -/
noncomputable section
namespace Channel
open Finset Real
open scoped Classical

lemma Law.entropyCopies {Ω A : Type} [Fintype Ω] (P : Law Ω) (k : ℕ) (f : Ω → A) :
    (P.iid k).H (fun x j => f (x j)) = k * P.H f := by
  have terms (x : Fin k → Ω) :
      (P.iid k).w x * log ((P.iid k).mass (fun y j => f (y j)) (fun j => f (x j))) =
      ∑ j, (P.iid k).w x * log (P.mass f (f (x j))) := by
    rw [P.iid_mass,← mul_sum]
    rcases ((P.iid k).nonneg x).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    rw [log_prod]
    intro j _
    apply ne_of_gt
    apply lt_of_lt_of_le _ (P.mass_ge f (x j))
    rcases (P.nonneg (x j)).eq_or_lt with h|h
    · exact False.elim (e.ne' (prod_eq_zero (f := fun i => P.w (x i)) (mem_univ j) h.symm))
    exact h
  unfold H
  simp_rw [terms]
  rw [sum_comm]
  have marg (j : Fin k) : ∑ x, (P.iid k).w x * log (P.mass f (f (x j))) =
      ∑ x, P.w x * log (P.mass f (f x)) :=
    productLaw_marginal (fun _ : Fin k => P) j (fun x => log (P.mass f (f x)))
  simp_rw [marg]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

variable {I : Type} [Fintype I] {s r : I → ℕ}

namespace Source
variable (w : Source s) (a : Gains s r) (k : ℕ)

def words (tx : ∀ i, (Fin k → w.alphabet i) → Fin (s i) → ℝ) : Source s where
  alphabet i := Fin k → w.alphabet i
  prob i := (w.prob i).iid k
  send := tx

variable (tx : ∀ i, (Fin k → w.alphabet i) → Fin (s i) → ℝ)
def transpose : (w.words k tx).Space ≃ (Fin k → w.Space) where
  toFun x t i := x i t
  invFun y i t := y t i
  left_inv _ := rfl
  right_inv _ := rfl

lemma permute (x : (w.words k tx).Space) :
    (w.words k tx).law.w x = (w.law.iid k).w (w.transpose k tx x) := by
  change (∏ i, ∏ t : Fin k, (w.prob i).w (x i t)) = ∏ t, ∏ i, (w.prob i).w (x i t)
  rw [prod_comm]

lemma transpose_sum (f : (Fin k → w.Space) → ℝ) :
    ∑ x, (w.words k tx).law.w x * f (w.transpose k tx x) =
      ∑ y, (w.law.iid k).w y * f y := by
  simp_rw [w.permute k tx]
  exact Equiv.sum_comp _ (fun y => (w.law.iid k).w y * f y)

lemma multiline {A : Type} (f : w.Space → A) :
    (w.words k tx).law.H (fun x t => f (w.transpose k tx x t)) = k * w.law.H f := by
  let g := fun (y : Fin k → w.Space) t => f (y t)
  have m (u : Fin k → A) :
      (w.words k tx).law.mass (fun x => g (w.transpose k tx x)) u =
      (w.law.iid k).mass g u := by
    simp only [Law.mass,sum_filter]
    simp_rw [w.permute k tx]
    refine Fintype.sum_equiv (w.transpose k tx) _ _ fun x => ?_
    by_cases he : g (w.transpose k tx x) = u <;> simp [he]
  rw [← Law.entropyCopies]
  change (w.words k tx).law.H (fun x => g (w.transpose k tx x)) = (w.law.iid k).H g
  unfold Law.H
  simp_rw [m]
  rw [w.transpose_sum k tx (fun y => log ((w.law.iid k).mass g (g y)))]

def noiselessWords (i : I) (x : (w.words k tx).Space) (t : Fin k) :=
  w.signal a i true (w.transpose k tx x t)

lemma letter_joint (i : I) :
    w.law.H (fun x => (x i,w.signal a i true x)) =
      w.law.H (fun x => x i) + w.law.H (w.signal a i false) := by
  refine Eq.trans ?_ (entropy_split w.prob i (w.signal a i false)
    (fun x y he => funext fun l => omit_self a w.send i l x y he))
  apply Law.H_eq
  intro x y
  simp only [Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  rw [funext_iff, funext_iff (f := w.signal a i false x)]
  apply forall_congr'
  intro l
  simp only [signal,observed,add_self,array,h,add_left_inj]

theorem wordGain (i : I) :
    let p := (w.words k tx).law
    let u := w.noiselessWords a k tx i
    p.H (fun x => x i) + p.H u - p.H (fun x => (x i,u x)) = k * w.gain a i := by
  intro p u
  have first : p.H (fun x => x i) = k * w.law.H (fun x => x i) :=
    w.multiline k tx (fun x => x i)
  have second : p.H u = k * w.law.H (w.signal a i true) :=
    w.multiline k tx (w.signal a i true)
  have pair : p.H (fun x => (x i,u x)) = k * w.law.H (fun x => (x i,w.signal a i true x)) := by
    rw [← w.multiline k tx]
    apply Law.H_eq
    intro x y
    change ((x i,u x) = (y i,u y)) ↔
      (fun t => (x i t,u x t)) = (fun t => (y i t,u y t))
    rw [Prod.mk.injEq,funext_iff (f := fun t => (x i t,u x t))]
    simp only [Prod.mk.injEq,forall_and]
    exact and_congr funext_iff funext_iff
  rw [first,second,pair,w.letter_joint,gain]
  ring

#print axioms wordGain
end Source
end Channel
