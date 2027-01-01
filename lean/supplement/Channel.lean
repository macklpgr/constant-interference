import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! # Finite encoding and entropy comparisons for real interference channels

Developed and written with OpenAI Codex under Mack Grenfell’s direction.
Adapted from the earlier partial formalization. No human mathematical review or peer review.
-/

/-! Finite-output Shannon entropy in bits and uniform fibre bounds. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Channel

variable {X A B C I Ω : Type}

/-- On each fibre of g, f takes at most k values. The domain need not be finite. -/
def Choices (k : ℕ) (f : X → A) (g : X → B) : Prop :=
  ∀ b, ∃ s : Finset A, s.card ≤ k ∧ ∀ x, g x = b → f x ∈ s

theorem Choices.comp {k : ℕ} {f : X → A} {g : X → B}
    (h : Choices k f g) (u : C → X) : Choices k (f ∘ u) (g ∘ u) := by
  intro b
  obtain ⟨s, hs, hx⟩ := h b
  exact ⟨s, hs, fun x => hx (u x)⟩

theorem Choices.map {k : ℕ} {f : X → A} {g : X → B}
    (h : Choices k f g) (u : A → C) : Choices k (u ∘ f) g := by
  intro b
  obtain ⟨s, hs, hx⟩ := h b
  exact ⟨s.image u, card_image_le.trans hs, fun x he => mem_image_of_mem _ (hx x he)⟩

theorem Choices.tuple [Fintype I] {f : I → X → A} {g : I → X → B} {k : I → ℕ}
    (h : ∀ i, Choices (k i) (f i) (g i)) :
    Choices (∏ i, k i) (fun x i => f i x) (fun x i => g i x) := by
  intro b
  choose s hs hx using fun i => h i (b i)
  let project : ((i : I) → ↥(s i)) → I → A := fun a i => a i
  refine ⟨univ.image project, card_image_le.trans ?_, ?_⟩
  · rw [card_univ, Fintype.card_pi]
    simp only [Fintype.card_coe]
    exact prod_le_prod fun i _ => hs i
  · intro x he
    exact mem_image.mpr ⟨fun i => ⟨f i x, hx i x (congrFun he i)⟩, mem_univ _, rfl⟩

/-- Zero-weight outcomes are allowed. -/
structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Law
variable [Fintype Ω] (P : Law Ω)

def mass (f : Ω → A) (a : A) : ℝ := ∑ x with f x = a, P.w x

/-- E[-log₂ Pr(f = f(ω))], with the zero-mass summands weighted by zero. -/
def H (f : Ω → A) : ℝ := -(∑ x, P.w x * log (P.mass f (f x))) / log 2

theorem H_eq {f : Ω → A} {g : Ω → B}
    (h : ∀ x y, f x = f y ↔ g x = g y) : P.H f = P.H g := by
  have hm (x : Ω) : P.mass f (f x) = P.mass g (g x) := by
    unfold mass
    congr 1
    ext y
    simp [h]
  simp only [H, hm]

private lemma cell {p q r k : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) (hr : p ≤ r)
    (hk : 0 < k) : p * (log q - log k - log r + 1) ≤ q / k := by
  rcases hp.eq_or_lt with e | e
  · rw [← e, zero_mul]
    exact div_nonneg (hp.trans hq) hk.le
  have hq' := e.trans_le hq
  have hr' := e.trans_le hr
  have h := Real.log_le_sub_one_of_pos (show 0 < q / k / p by positivity)
  rw [log_div (by positivity) e.ne', log_div hq'.ne' hk.ne'] at h
  have h' := log_le_log e hr
  calc
    _ ≤ p * (q / k / p) := mul_le_mul_of_nonneg_left (by linarith) hp
    _ = _ := mul_div_cancel₀ _ e.ne'

private theorem fibre {k : A → ℝ} (hk : ∀ a, 0 < k a) {f : Ω → A} {g : Ω → B}
    (h : ∀ b, ∃ s : Finset A, (∑ a ∈ s, (k a)⁻¹) ≤ 1 ∧ ∀ x, g x = b → f x ∈ s) (b : B) :
    (∑ x with g x = b, P.w x *
      (log (P.mass g (g x)) - log (k (f x)) - log (P.mass f (f x)) + 1)) ≤ P.mass g b := by
  obtain ⟨s, hs, hmem⟩ := h b
  let t := univ.filter fun x => g x = b
  have ht : ∀ x ∈ t, f x ∈ s := fun x hx => hmem x (mem_filter.mp hx).2
  rw [← sum_fiberwise_of_maps_to ht]
  calc
    _ ≤ ∑ a ∈ s, P.mass g b / k a := by
      refine sum_le_sum fun a _ => ?_
      let u := t.filter fun x => f x = a
      have hu : u ⊆ t := filter_subset _ _
      have hv : u ⊆ univ.filter (fun x => f x = a) := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      calc
        _ = (∑ x ∈ u, P.w x) * (log (P.mass g b) - log (k a) - log (P.mass f a) + 1) := by
          rw [sum_mul]
          refine sum_congr rfl fun x hx => ?_
          rw [(mem_filter.mp (hu hx)).2, (mem_filter.mp hx).2]
        _ ≤ _ := cell (sum_nonneg fun x _ => P.nonneg x)
          (sum_le_sum_of_subset_of_nonneg hu fun x _ _ => P.nonneg x)
          (sum_le_sum_of_subset_of_nonneg hv fun x _ _ => P.nonneg x) (hk a)
    _ ≤ P.mass g b := by
      have hb : 0 ≤ P.mass g b := sum_nonneg fun x _ => P.nonneg x
      simp only [div_eq_mul_inv, ← mul_sum]
      exact mul_le_of_le_one_right hb hs

def bits (k : ℕ) : ℝ := log k / log 2

/-- A fibre may be charged by variable lengths with Kraft sum at most one. -/
theorem H_kraft {k : A → ℝ} (hk : ∀ a, 0 < k a) {f : Ω → A} {g : Ω → B}
    (h : ∀ b, ∃ s : Finset A, (∑ a ∈ s, (k a)⁻¹) ≤ 1 ∧ ∀ x, g x = b → f x ∈ s) :
    P.H f ≤ P.H g + (∑ x, P.w x * log (k (f x))) / log 2 := by
  have ht : ∀ x ∈ (univ : Finset Ω), g x ∈ univ.image g :=
    fun x hx => mem_image_of_mem _ hx
  have hi := sum_le_sum (s := univ.image g) (fun b _ => P.fibre hk h b)
  conv_rhs at hi => unfold mass
  rw [sum_fiberwise_of_maps_to ht, sum_fiberwise_of_maps_to ht] at hi
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
    P.total] at hi
  unfold H
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (log_pos (by norm_num : (1 : ℝ) < 2)).le

theorem H_le {k : ℕ} (hk : 0 < k) {f : Ω → A} {g : Ω → B} (h : Choices k f g) :
    P.H f ≤ P.H g + bits k := by
  have hp : (0 : ℝ) < k := by positivity
  have h' (b : B) : ∃ s : Finset A, (∑ _a ∈ s, (k : ℝ)⁻¹) ≤ 1 ∧ ∀ x, g x = b → f x ∈ s := by
    obtain ⟨s,hs,hm⟩ := h b
    refine ⟨s,?_,hm⟩
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one hp]
    exact_mod_cast hs
  simpa only [← sum_mul, P.total, one_mul, bits] using
    P.H_kraft (k := fun _ => (k : ℝ)) (fun _ => hp) h'

theorem H_tuple_le [Fintype I] {k : ℕ} (hk : 0 < k) {f : I → Ω → A} {g : I → Ω → B}
    (h : ∀ i, Choices k (f i) (g i)) :
    P.H (fun x i => f i x) ≤ P.H (fun x i => g i x) + Fintype.card I * bits k := by
  have ht := Choices.tuple (k := fun _ => k) h
  rw [prod_const, card_univ] at ht
  simpa only [bits, Nat.cast_pow, log_pow, mul_div_assoc] using P.H_le (pow_pos hk _) ht

end Law
end Channel
end

/-! Simultaneously separate finite output words with a shared real projection. -/
noncomputable section
open Finset
open scoped Classical
namespace Channel

variable {T J R X Ω : Type} [Fintype T] [Fintype J] [Fintype R]

def dot (a x : T → ℝ) : ℝ := ∑ i, a i * x i

/-- Avoid finitely many proper linear hyperplanes by perturbing one coordinate. -/
theorem avoid (s : Finset (T → ℝ)) :
    ∃ w : T → ℝ, ∀ x ∈ s, x ≠ 0 → dot w x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases ha : a = 0
    · exact ⟨w, by simpa [ha] using hw⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    change a i ≠ 0 at hi
    obtain ⟨t, ht⟩ := ((insert a s).image (fun x => -dot w x / x i)).exists_notMem
    let v := fun j => w j + if i = j then t else 0
    refine ⟨v, fun x hx hn he => ?_⟩
    have h : dot w x + t * x i = 0 := by
      simpa [v, dot, add_mul, sum_add_distrib, ite_mul] using he
    by_cases hz : x i = 0
    · have hxa : x ≠ a := fun e => hi (e ▸ hz)
      exact hw x ((mem_insert.mp hx).resolve_left hxa) hn (by simpa [hz] using h)
    · exact ht (mem_image.mpr ⟨x, hx, (eq_div_iff hz).mpr (by linarith) |>.symm⟩)

theorem separate {s : Set (T → ℝ)} (hs : s.Finite) :
    ∃ w : T → ℝ, Set.InjOn (dot w) s := by
  let d := (hs.prod hs).image (fun p => p.1 - p.2)
  obtain ⟨w, hw⟩ := avoid d.toFinset
  refine ⟨w, fun x hx y hy hxy => ?_⟩
  by_contra hn
  have hm : x - y ∈ d.toFinset :=
    d.mem_toFinset.mpr ⟨(x,y), ⟨hx,hy⟩, rfl⟩
  apply hw _ hm (sub_ne_zero.mpr hn)
  simpa [dot, mul_sub, sum_sub_distrib] using sub_eq_zero.mpr hxy

theorem interchange (a : J → ℝ) (w : T → ℝ) (x : J → T → ℝ) :
    dot a (fun j => dot w (x j)) = dot w (fun t => dot a (fun j => x j t)) := by
  simp only [dot, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem finite_tuple {A : Type} (f : T → X → A)
    (hf : ∀ t, (Set.range (f t)).Finite) :
    (Set.range (fun x t => f t x)).Finite := by
  apply (Set.Finite.pi' hf).subset
  rintro _ ⟨x, rfl⟩ t
  exact ⟨x, rfl⟩

def output (a : J → ℝ) (f : X → ℝ) (x : J → X) : ℝ := dot a (f ∘ x)

/-- The same scalar function works on every coordinate, every input and every row. -/
theorem compress (a : R → J → ℝ) (c : T → X → ℝ)
    (hc : ∀ t, (Set.range (c t)).Finite) :
    ∃ w : T → ℝ, let f := fun x => dot w (fun t => c t x)
                 (Set.range f).Finite ∧ ∀ r x y, output (a r) f x = output (a r) f y ↔
                   ∀ t, output (a r) (c t) x = output (a r) (c t) y := by
  let words := fun (r : R) (x : J → X) (t : T) => output (a r) (c t) x
  have h (r : R) : (Set.range (words r)).Finite := by
    apply finite_tuple (fun t => output (a r) (c t))
    intro t
    have h' := finite_tuple (fun j (x : J → X) => c t (x j))
      (fun j => (hc t).subset (by rintro _ ⟨x, rfl⟩; exact ⟨x j, rfl⟩))
    exact (h'.image (dot (a r))).subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩)
  have hs := (Set.finite_univ (α := R)).biUnion (fun r _ => h r)
  obtain ⟨w, hw⟩ := separate hs
  refine ⟨w, ( (finite_tuple c hc).image (dot w)).subset ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · intro r x y
    have hm (z : J → X) : words r z ∈ ⋃ r ∈ (Set.univ : Set R), Set.range (words r) :=
      Set.mem_iUnion₂.mpr ⟨r, Set.mem_univ _, z, rfl⟩
    have eqn (z : J → X) :
        output (a r) (fun u => dot w (fun t => c t u)) z = dot w (words r z) :=
      interchange (a r) w (fun j t => c t (z j))
    rw [eqn x, eqn y]
    exact ⟨fun e t => congrFun (hw (hm x) (hm y) e) t, fun e => congrArg (dot w) (funext e)⟩

/-- Compress time once, preserving the entropy of every sublist of rows
(in particular, every single row and every receiver's joint observation). -/
theorem compress_time [Fintype Ω] (a : R → J → ℝ) (z : Ω → T → J → ℝ) :
    ∃ w : T → ℝ, ∀ (P : Law Ω) (I : Type) (rows : I → R),
      P.H (fun x i => dot (a (rows i)) (fun j => dot w (fun t => z x t j))) =
      P.H (fun x (p : I × T) => dot (a (rows p.1)) (z x p.2)) := by
  obtain ⟨w, _, hw⟩ := compress a (fun t (p : Ω × J) => z p.1 t p.2)
    (fun _ => Set.finite_range _)
  refine ⟨w, fun P I rows => P.H_eq ?_⟩
  intro x y
  have h (i : I) := hw (rows i) (fun j => (x,j)) (fun j => (y,j))
  constructor
  · intro e
    exact funext fun p => (h p.1).mp (congrFun e p.1) p.2
  · intro e
    exact funext fun i => (h i).mpr (fun t => congrFun e (i,t))

end Channel
end

/-! From a one-trial bound for each integer difference to a single scalar encoder. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Channel

variable {D X A B C J R : Type}

theorem Choices.condition {k : ℕ} {f : X → A} {g : X → B} {u : X → C}
    (h : Choices k f g) (e : ∀ x y, u x = u y → g x = g y) :
    Choices k f u := by
  intro c
  by_cases hc : ∃ x, u x = c
  · obtain ⟨x, rfl⟩ := hc
    obtain ⟨s, hs, hm⟩ := h (g x)
    exact ⟨s, hs, fun y hy => hm y (e y x hy)⟩
  exact ⟨∅, by simp, fun x hx => (hc ⟨x,hx⟩).elim⟩

theorem Choices.diameter {L : ℕ} {f : X → ℤ} {g : X → B}
    (h : ∀ x y, g x = g y → |f x - f y| ≤ (L : ℤ)) :
    Choices (2*L+1) f g := by
  intro b
  by_cases hb : ∃ x, g x = b
  · obtain ⟨x, rfl⟩ := hb
    refine ⟨Icc (f x - L) (f x + L), ?_, ?_⟩
    · rw [Int.card_Icc]
      omega
    · intro y hy
      have := abs_le.mp (h y x hy)
      rw [mem_Icc]
      omega
  exact ⟨∅, by simp, fun x hx => (hb ⟨x,hx⟩).elim⟩

section Trials
variable [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
    (bad : ℤ → Set D) {ρ : ℝ}

/-- Greedily reduce the surviving set using its expected cardinality. -/
theorem thin (s : Finset ℤ)
    (hb : ∀ z ∈ s, MeasurableSet (bad z) ∧ μ.real (bad z) ≤ ρ) :
    ∃ d, ((s.filter fun z => d ∈ bad z).card : ℝ) ≤ s.card * ρ := by
  let F : ℤ → D → ℝ := fun z => (bad z).indicator 1
  have hi (z) (hz : z ∈ s) : Integrable (F z) μ :=
    (integrable_const (1 : ℝ)).indicator (hb z hz).1
  obtain ⟨d, hd⟩ := exists_le_integral (integrable_finsetSum s hi)
  refine ⟨d, ?_⟩
  calc
    _ = ∑ z ∈ s, F z d := by
      rw [card_filter]
      simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, F,
        Set.indicator_apply, Pi.one_apply]
    _ ≤ ∫ u, ∑ z ∈ s, F z u ∂μ := hd
    _ ≤ ∑ _z ∈ s, ρ := by
      rw [integral_finsetSum s hi]
      refine sum_le_sum fun z hz => ?_
      rw [show F z = (bad z).indicator (1 : D → ℝ) from rfl,
        integral_indicator_one (hb z hz).1]
      exact (hb z hz).2
    _ = _ := by simp

/-- The event is indexed by an integer, never by pairs of real inputs. -/
theorem select_trials (s : Finset ℤ) (n : ℕ) (hρ : 0 ≤ ρ)
    (hb : ∀ z ∈ s, MeasurableSet (bad z) ∧ μ.real (bad z) ≤ ρ)
    (hsmall : (s.card : ℝ) * ρ ^ n < 1) :
    ∃ d : Fin n → D, ∀ z ∈ s, ¬ ∀ i, d i ∈ bad z := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero, mul_one] at hsmall
    have hs : s.card < 1 := by exact_mod_cast hsmall
    have : s = ∅ := card_eq_zero.mp (by omega)
    exact ⟨Fin.elim0, by simp [this]⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := thin μ bad s hb
    have ha := mul_le_mul_of_nonneg_right hd (pow_nonneg hρ n)
    rw [mul_assoc, ← pow_succ'] at ha
    obtain ⟨ds, hds⟩ := ih _ (fun z hz => hb z (mem_filter.mp hz).1) (ha.trans_lt hsmall)
    refine ⟨Fin.cons d ds, fun z hz hall => ?_⟩
    exact hds z (mem_filter.mpr ⟨hz, by simpa using hall 0⟩)
      (fun i => by simpa using hall i.succ)
end Trials

variable [Fintype J] [Fintype R] [MeasurableSpace X]

/-- Forward and reverse conditional range bounds for all prescribed rows. -/
structure Encoding (a : R → J → ℝ) (bin : R → (J → X) → ℤ)
    (f : X → ℝ) (K C : ℕ) : Prop where
  measurable : Measurable f
  finite : (Set.range f).Finite
  forward : ∀ r, Choices K (output (a r) f) (bin r)
  reverse : ∀ r, Choices C (bin r) (output (a r) f)
  diameter : ∀ r x y, output (a r) f x = output (a r) f y → |bin r x - bin r y| < (C : ℤ)

/-- Finite-scale simultaneous encoding. A collision of one trial must imply
membership in the same bad set for that difference, uniformly over rows. -/
theorem amplify [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
    (a : R → J → ℝ) (bin : R → (J → X) → ℤ) (c : D → X → ℝ)
    (bad : ℤ → Set D) (far : Finset ℤ) (L B n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hc : ∀ d, Measurable (c d) ∧ (Set.range (c d)).Finite)
    (hforward : ∀ d r, Choices B (output (a r) (c d)) (bin r))
    (hfar : ∀ r x y, (L : ℤ) < |bin r x - bin r y| → bin r x - bin r y ∈ far)
    (hbad : ∀ z ∈ far, MeasurableSet (bad z) ∧ μ.real (bad z) ≤ ρ)
    (hcollision : ∀ d r x y, output (a r) (c d) x = output (a r) (c d) y →
      d ∈ bad (bin r x - bin r y))
    (hsmall : (far.card : ℝ) * ρ ^ n < 1) :
    ∃ f, Encoding a bin f (B ^ n) (2*L+1) := by
  obtain ⟨d, hd⟩ := select_trials μ bad far n hρ hbad hsmall
  obtain ⟨w, hf, hw⟩ := compress a (fun i => c (d i)) (fun i => (hc (d i)).2)
  let f := fun x => dot w (fun i => c (d i) x)
  have diam (r : R) (x y : J → X) (e : output (a r) f x = output (a r) f y) :
      |bin r x - bin r y| ≤ (L : ℤ) := by
    by_contra! h
    exact hd _ (hfar r x y h) (fun i => hcollision _ r x y ((hw r x y).mp e i))
  refine ⟨f, ?_, hf, ?_, fun r => Choices.diameter (diam r),
    fun r x y e => lt_of_le_of_lt (diam r x y e) (by omega)⟩
  · exact Finset.measurable_sum _ fun i _ => (hc (d i)).1.const_mul (w i)
  · intro r
    let g := fun (x : J → X) i => output (a r) (c (d i)) x
    have h := Choices.tuple (k := fun _ => B) (f := fun i => output (a r) (c (d i)))
      (g := fun _ => bin r) (fun i => hforward (d i) r)
    rw [prod_const, card_univ, Fintype.card_fin] at h
    have hg : Choices (B ^ n) g (bin r) := h.condition (fun _ _ e => funext fun _ => e)
    have he : output (a r) f = dot w ∘ g :=
      funext fun x => interchange (a r) w (fun j i => c (d i) (x j))
    rw [he]
    exact hg.map _

end Channel
end

/-! The finite entropy comparisons in the converse. -/
noncomputable section
open Finset
open scoped Classical
namespace Channel

variable {X Ω R J I T : Type} [Fintype Ω]

theorem Law.H_const (P : Law Ω) : P.H (fun _ => ()) = 0 := by
  simp [Law.H, Law.mass, P.total]

theorem Law.H_range [Fintype I] (P : Law Ω) {f : I → Ω → X} {k : ℕ} (hk : 0 < k)
    (h : ∀ i, Choices k (f i) (fun _ => ())) :
    P.H (fun x i => f i x) ≤ Fintype.card I * Law.bits k := by
  have he : P.H (fun _ : Ω => fun _ : I => ()) = 0 :=
    (P.H_eq (g := fun _ => ()) (fun _ _ => by simp)).trans P.H_const
  simpa only [he, zero_add] using P.H_tuple_le hk (g := fun _ _ => ()) h

/-- Independence of users, each of whom may hold a whole vector or block. -/
def Law.Independent {U A : Type} [Fintype U] (P : Law Ω) (x : Ω → U → A) : Prop :=
  ∀ E : U → Set A, (∑ ω with ∀ u, x ω u ∈ E u, P.w ω) =
    ∏ u, ∑ ω with x ω u ∈ E u, P.w ω

theorem Law.Independent.local_map {U A B : Type} [Fintype U] {P : Law Ω} {x : Ω → U → A}
    (h : P.Independent x) (f : U → A → B) :
    P.Independent (fun ω u => f u (x ω u)) := by
  intro E
  simpa [Set.mem_preimage] using h (fun u => f u ⁻¹' E u)

variable [Fintype J] [Fintype R] [Fintype T] [MeasurableSpace X]
  {a : R → J → ℝ} {bin : R → (J → X) → ℤ} {f : X → ℝ}
  {K C : ℕ}

/-- Input to a single channel use, after applying f and compressing time. -/
def pack (f : X → ℝ) (w : T → ℝ) (z : Ω → T → J → X) (ω : Ω) (j : J) :=
  dot w fun t => f (z ω t j)

def observed (a : R → J → ℝ) (x : Ω → J → ℝ) (rows : I → R) (ω : Ω) (i : I) :=
  dot (a (rows i)) (x ω)

def grid (bin : R → (J → X) → ℤ) (z : Ω → T → J → X)
    (rows : I → R) (ω : Ω) (p : I × T) := bin (rows p.1) (z ω p.2)

/-- The common weights can be chosen before the probability law or receiver.
No independence is needed. -/
theorem Encoding.block (h : Encoding a bin f K C) (hk : 0 < K) (hc : 0 < C)
    (z : Ω → T → J → X) :
    ∃ w : T → ℝ, ∀ (P : Law Ω) (I : Type) [Fintype I] (rows : I → R),
      let m : ℝ := Fintype.card I * (Fintype.card T : ℝ)
      let H₁ := P.H (observed a (pack f w z) rows)
      let H₀ := P.H (grid bin z rows)
      H₁ ≤ H₀ + m * Law.bits K ∧ H₀ ≤ H₁ + m * Law.bits C := by
  obtain ⟨w, hw⟩ := compress_time a (fun ω t j => f (z ω t j))
  refine ⟨w, fun P I _ rows => ?_⟩
  let seq := fun (p : I × T) (ω : Ω) => output (a (rows p.1)) f (z ω p.2)
  let b := fun (p : I × T) (ω : Ω) => bin (rows p.1) (z ω p.2)
  have e : P.H (observed a (pack f w z) rows) = P.H (fun ω p => seq p ω) := hw P I rows
  have hu := P.H_tuple_le hk (f := seq) (g := b)
    (fun p => (h.forward (rows p.1)).comp (fun ω => z ω p.2))
  have hl := P.H_tuple_le hc (f := b) (g := seq)
    (fun p => (h.reverse (rows p.1)).comp (fun ω => z ω p.2))
  rw [Fintype.card_prod, Nat.cast_mul] at hu hl
  dsimp only
  rw [e]
  exact ⟨hu, hl⟩

/-- Quantized total minus interference, and the scalar denominator bound.
The error uses the reverse cost for the total and forward cost for interference. -/
theorem Encoding.converse (h : Encoding a bin f K C) (hk : 0 < K) (hc : 0 < C)
    (z : Ω → T → J → X) {M : ℕ} (hm : 0 < M)
    (hb : ∀ r, Choices M (bin r) (fun _ => ())) :
    ∃ w : T → ℝ, ∀ P : Law Ω,
      (∀ (I : Type) [Fintype I] (total interf : I → R),
        P.H (grid bin z total) - P.H (grid bin z interf) ≤
        P.H (observed a (pack f w z) total) - P.H (observed a (pack f w z) interf) +
        (Fintype.card I : ℝ) * Fintype.card T * (Law.bits C + Law.bits K)) ∧
      (∀ r, P.H (fun ω => dot (a r) (pack f w z ω)) ≤
        Fintype.card T * (Law.bits M + Law.bits K)) := by
  obtain ⟨w, hw⟩ := h.block hk hc z
  refine ⟨w, fun P => ⟨?_, ?_⟩⟩
  · intro I _ total interf
    have ht := (hw P I total).2
    have hi := (hw P I interf).1
    linarith
  · intro r
    let rows := fun _ : Unit => r
    have he : P.H (fun ω => dot (a r) (pack f w z ω)) =
        P.H (observed a (pack f w z) rows) := by
      apply P.H_eq
      exact fun _ _ => ⟨fun e => funext fun _ => e, fun e => congrFun e ()⟩
    have ht := (hw P Unit rows).1
    have hb' : P.H (grid bin z rows) ≤ (Fintype.card (Unit × T) : ℝ) * Law.bits M :=
      P.H_range (I := Unit × T) (f := fun (p : Unit × T) ω => bin r (z ω p.2)) hm
        (fun p => (hb r).comp (fun ω => z ω p.2))
    simp only [Fintype.card_prod, Fintype.card_unit, one_mul, Nat.cast_one] at ht hb'
    rw [he, mul_add]
    exact ht.trans (add_le_add hb' le_rfl)

end Channel
end

/-! The two multiplier identities, rounding and the interior congruence. -/
noncomputable section
open Finset
open scoped Classical
namespace Channel

variable {R J I H G : Type} [Fintype J] [Fintype I] [Fintype H] [Fintype G]

/-- I indexes the probes before multiplication. H and G index the interior
and boundary after multiplication. The hypotheses encode the two expansions
of the coefficient action, including the transpose in the dual expansion. -/
structure Table (a : R → J → ℝ) (I H G : Type) [Fintype I] [Fintype H] [Fintype G] where
  q : ℝ
  qne : q ≠ 0
  u : I → ℝ
  y : I → ℝ
  v : H → ℝ
  basis : H ⊕ G → ℝ
  A : R → H ⊕ G → J → I → ℤ
  synth : ∀ r j i, q * a r j * y i = ∑ k, basis k * (A r k j i : ℝ)
  probe : ∀ r h j, ∑ i, (A r (.inl h) j i : ℝ) * u i = v h * a r j
  unique : Function.Injective (fun z : H ⊕ G → ℤ => dot basis (fun k => (z k : ℝ)))
  B : ℕ
  V : ℕ
  bound : ∀ r k, (∑ j, ∑ i, |A r k j i|) ≤ (B : ℤ)
  speed : ∀ h, |v h| ≤ V

def binOf (a : J → ℝ) (x : J → ℝ) : ℤ := ⌊dot a x⌋

namespace Table
variable {a : R → J → ℝ} (t : Table a I H G)

def round (θ x : ℝ) (i : I) : ℤ := ⌊θ * t.u i * x⌋

def code (M : ℕ) (θ x : ℝ) : ℝ :=
  ∑ i, t.y i * ((t.round θ x i % (M : ℤ) : ℤ) : ℝ)

def lin (r : R) (k : H ⊕ G) (z : J → I → ℤ) : ℤ :=
  ∑ j, ∑ i, t.A r k j i * z j i

def raw (θ : ℝ) (r : R) (k : H ⊕ G) (x : J → ℝ) :=
  t.lin r k (fun j i => t.round θ (x j) i)

def coord (M : ℕ) (θ : ℝ) (r : R) (k : H ⊕ G) (x : J → ℝ) :=
  t.lin r k (fun j i => t.round θ (x j) i % (M : ℤ))

def carry (M : ℕ) (θ : ℝ) (r : R) (k : H ⊕ G) (x : J → ℝ) :=
  t.lin r k (fun j i => t.round θ (x j) i / (M : ℤ))

theorem expand (M : ℕ) (θ : ℝ) (r : R) (x : J → ℝ) :
    t.q * output (a r) (t.code M θ) x =
    dot t.basis (fun k => (t.coord M θ r k x : ℝ)) := by
  simp only [output, dot, Function.comp_apply, code, coord, lin, Int.cast_sum,
    Int.cast_mul, mul_sum]
  rw [show (∑ k, ∑ j, ∑ i, t.basis k * ((t.A r k j i : ℝ) *
      ((t.round θ (x j) i % (M : ℤ) : ℤ) : ℝ))) = _ from sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := (univ : Finset (H ⊕ G)))]
  refine sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc, t.synth, sum_mul]

theorem collision (M : ℕ) (θ : ℝ) (r : R) (x y : J → ℝ)
    (he : output (a r) (t.code M θ) x = output (a r) (t.code M θ) y) (k : H ⊕ G) :
    t.coord M θ r k x = t.coord M θ r k y := by
  have h := congrArg (fun b => t.q * b) he
  rw [t.expand, t.expand] at h
  have eq : (fun l => t.coord M θ r l x) = (fun l => t.coord M θ r l y) := t.unique h
  exact congrFun eq k

theorem split_mod {M : ℕ} (hm : 0 < M) (θ : ℝ) (r : R) (k : H ⊕ G) (x : J → ℝ) :
    t.raw θ r k x = t.coord M θ r k x + (M : ℤ) * t.carry M θ r k x := by
  simp only [raw, coord, carry, lin, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  let b := t.round θ (x j) i
  have hm' : (0 : ℤ) < M := by exact_mod_cast hm
  have h : b % (M : ℤ) + (M : ℤ) * (b / (M : ℤ)) = b :=
    ((Int.ediv_emod_unique hm').mp ⟨rfl, rfl⟩).1
  rw [mul_left_comm (M : ℤ), ← mul_add, h]

theorem magnitude {M : ℕ} (hm : 0 < M) (θ : ℝ) (r : R) (k : H ⊕ G) (x : J → ℝ) :
    |t.coord M θ r k x| ≤ (M : ℤ) * t.B := by
  have hm' : (0 : ℤ) < M := by exact_mod_cast hm
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (t.bound r k) hm'.le))
  simp only [mul_sum]
  refine sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (Int.emod_nonneg _ hm'.ne'), mul_comm]
  exact mul_le_mul_of_nonneg_right (Int.emod_lt_of_pos _ hm').le (abs_nonneg _)

private lemma floor_error (z : ℝ) : |(⌊z⌋ : ℝ) - z| ≤ 1 := by
  have := Int.floor_le z
  have := Int.lt_floor_add_one z
  rw [abs_le]
  constructor <;> linarith

theorem interior (θ : ℝ) (r : R) (h : H) (x : J → ℝ) :
    |(t.raw θ r (.inl h) x : ℝ) - θ * t.v h * dot (a r) x| ≤ t.B := by
  have he : θ * t.v h * dot (a r) x =
      ∑ j, ∑ i, (t.A r (.inl h) j i : ℝ) * (θ * t.u i * x j) := by
    rw [dot, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    calc
      _ = θ * (t.v h * a r j) * x j := by ring
      _ = _ := by
        rw [← t.probe r h j, mul_sum, sum_mul]
        exact sum_congr rfl fun i _ => by ring
  have hb := Int.cast_le (R := ℝ) |>.mpr (t.bound r (.inl h))
  simp only [Int.cast_sum, Int.cast_abs, Int.cast_natCast] at hb
  rw [he]
  simp only [raw, lin, Int.cast_sum, Int.cast_mul, ← sum_sub_distrib]
  refine le_trans ((abs_sum_le_sum_abs _ _).trans ?_) hb
  refine sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (floor_error _)

theorem bin_error {θ : ℝ} (hθ : |θ| ≤ 1) (r : R) (h : H) (x : J → ℝ) :
    |(t.raw θ r (.inl h) x : ℝ) - θ * t.v h * (binOf (a r) x : ℝ)| ≤
      (t.B : ℝ) + t.V := by
  refine (abs_sub_le _ (θ * t.v h * dot (a r) x) _).trans
    (add_le_add (t.interior θ r h x) ?_)
  rw [← mul_sub, abs_mul, abs_mul]
  have he : |dot (a r) x - (binOf (a r) x : ℝ)| ≤ 1 := by
    rw [abs_sub_comm]
    exact floor_error _
  exact (mul_le_of_le_one_right (by positivity) he).trans
    ((mul_le_of_le_one_left (abs_nonneg _) hθ).trans (t.speed h))

end Table
end Channel
end

/-! Count the interior and boundary values separately, and isolate the
exceptional event required for the torus-flow estimate. -/
noncomputable section
open Finset
open scoped Classical
namespace Channel

variable {X A B C : Type} {J R I H G : Type} [Fintype J] [Fintype I] [Fintype H] [Fintype G]

theorem Choices.pair {f : X → A} {g : X → B} {b : X → C} {m n : ℕ}
    (hf : Choices m f b) (hg : Choices n g b) : Choices (m*n) (fun x => (f x,g x)) b := by
  intro c
  obtain ⟨s, hs, h⟩ := hf c
  obtain ⟨t, ht, h'⟩ := hg c
  exact ⟨s ×ˢ t, by rw [card_product]; exact Nat.mul_le_mul hs ht,
    fun x e => mem_product.mpr ⟨h x e, h' x e⟩⟩

theorem Choices.family [Fintype X] {k : X → ℕ} {f : X → A → B} {b : A → C}
    (h : ∀ i, Choices (k i) (f i) b) :
    Choices (∏ i, k i) (fun x i => f i x) b :=
  (Choices.tuple (g := fun _ => b) h).condition (fun _ _ e => funext fun _ => e)

namespace Table
variable {a : R → J → ℝ} (t : Table a I H G)

def radius := 2 * (t.B + t.V)

theorem diff {θ : ℝ} (hθ : |θ| ≤ 1) (r : R) (h : H) (x y : J → ℝ) :
    |((t.raw θ r (.inl h) x - t.raw θ r (.inl h) y : ℤ) : ℝ) -
      θ * t.v h * ((binOf (a r) x - binOf (a r) y : ℤ) : ℝ)| ≤ t.radius := by
  have hx := abs_le.mp (t.bin_error hθ r h x)
  have hy := abs_le.mp (t.bin_error hθ r h y)
  rw [abs_le, radius]
  push_cast
  constructor <;> linarith

theorem same_bin {θ : ℝ} (hθ : |θ| ≤ 1) (r : R) (h : H) (x y : J → ℝ)
    (he : binOf (a r) x = binOf (a r) y) :
    |t.raw θ r (.inl h) x - t.raw θ r (.inl h) y| ≤ (t.radius : ℤ) := by
  have hd := t.diff hθ r h x y
  rw [he, sub_self, Int.cast_zero, mul_zero, sub_zero, ← Int.cast_abs] at hd
  exact_mod_cast hd

theorem choices_output {M : ℕ} {θ : ℝ} {r : R} {k : ℕ}
    (hc : Choices k (fun x l => t.coord M θ r l x) (binOf (a r))) :
    Choices k (output (a r) (t.code M θ)) (binOf (a r)) := by
  let decode := fun z : H ⊕ G → ℤ => dot t.basis (fun l => (z l : ℝ)) / t.q
  have he : output (a r) (t.code M θ) = decode ∘ (fun x l => t.coord M θ r l x) := by
    funext x
    exact (eq_div_iff t.qne).mpr ((mul_comm _ _).trans (t.expand M θ r x))
  rw [he]
  exact hc.map _

theorem unwrapped (θ : ℝ) (r : R) (k : H ⊕ G) (x : J → ℝ) :
    t.coord 0 θ r k x = t.raw θ r k x := by simp [coord, raw]

/-- Interior values are specified by the unwrapped integer and a carry,
each ranging over a bounded interval independent of M in a fixed bin. -/
def insideCost := (2*t.radius+1) * (2*(t.radius+2*t.B)+1)

theorem inside {M : ℕ} (hm : 0 < M) {θ : ℝ} (hθ : |θ| ≤ 1) (r : R) (h : H) :
    Choices t.insideCost (t.coord M θ r (.inl h)) (binOf (a r)) := by
  let k : H ⊕ G := .inl h
  have hr := Choices.diameter (t.same_bin hθ r h)
  have hc : Choices (2*(t.radius+2*t.B)+1) (t.carry M θ r k) (binOf (a r)) := by
    apply Choices.diameter
    intro x y e
    have hM : (0 : ℤ) < M := by exact_mod_cast hm
    apply Int.le_of_mul_le_mul_left _ hM
    rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM]
    have hu := t.same_bin hθ r h x y e
    have hv : |t.raw θ r k x - t.raw θ r k y| ≤ (M : ℤ) * t.radius :=
      hu.trans (le_mul_of_one_le_left (by positivity) (by omega))
    have hx := abs_le.mp (t.magnitude hm θ r k x)
    have hy := abs_le.mp (t.magnitude hm θ r k y)
    rw [t.split_mod hm, t.split_mod hm, abs_le] at hv
    rw [abs_le]
    push_cast
    constructor <;> linarith
  have he : t.coord M θ r k = (fun z : ℤ × ℤ => z.1 - M * z.2) ∘
      (fun x => (t.raw θ r k x, t.carry M θ r k x)) := by
    funext x
    simp only [Function.comp_apply, t.split_mod hm, add_sub_cancel_right]
  exact he.symm ▸ (hr.pair hc).map (fun z : ℤ × ℤ => z.1 - M * z.2)

def cost (M : ℕ) :=
  t.insideCost ^ Fintype.card H * (2*(M*t.B)+1) ^ Fintype.card G

theorem forward {M : ℕ} (hm : 0 < M) {θ : ℝ} (hθ : |θ| ≤ 1) (r : R) :
    Choices (t.cost M) (output (a r) (t.code M θ)) (binOf (a r)) := by
  let K := Sum.elim (fun _ : H => t.insideCost) (fun _ : G => 2*(M*t.B)+1)
  have he : t.cost M = ∏ k, K k := by simp [cost, K, Fintype.prod_sum_type]
  rw [he]
  apply t.choices_output
  apply Choices.family
  intro k
  cases k with
  | inl h => exact t.inside hm hθ r h
  | inr g =>
    intro b
    refine ⟨Icc (-(M : ℤ) * t.B) ((M : ℤ) * t.B), ?_, fun x _ => ?_⟩
    · change _ ≤ 2*(M*t.B)+1
      rw [Int.card_Icc, neg_mul]
      have e : (M : ℤ) * t.B = ((M*t.B : ℕ) : ℤ) := by simp
      rw [e]
      omega
    · rw [mem_Icc, neg_mul]
      exact abs_le.mp (t.magnitude hm θ r _ x)

def bad (M : ℕ) (z : ℤ) (θ : ℝ) : Prop :=
  ∀ h, ∃ m : ℤ, |(M : ℝ) * m - θ * t.v h * z| ≤ t.radius

theorem necessary {M : ℕ} (hm : 0 < M) {θ : ℝ} (hθ : |θ| ≤ 1) (r : R)
    (x y : J → ℝ) (e : output (a r) (t.code M θ) x = output (a r) (t.code M θ) y) :
    t.bad M (binOf (a r) x - binOf (a r) y) θ := by
  intro h
  refine ⟨t.carry M θ r (.inl h) x - t.carry M θ r (.inl h) y, ?_⟩
  have hd := t.diff hθ r h x y
  rw [t.split_mod hm, t.split_mod hm, t.collision M θ r x y e,
    add_sub_add_left_eq_sub, ← mul_sub, Int.cast_mul, Int.cast_natCast] at hd
  exact hd

end Table
end Channel
end

/-! Construct the coefficient table for any finite family of algebraic reals. -/
noncomputable section
open Finset Module Algebra
open scoped Classical
namespace Channel

variable {R J I : Type} [Fintype R] [Fintype J] [Fintype I]

theorem denominators (x : I → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∃ z : I → ℤ, ∀ i, (z i : ℚ) = q * x i := by
  let q := ∏ i, (x i).den
  have h (i : I) : ∃ n : ℕ, q = (x i).den * n :=
    dvd_prod_of_mem (fun j => (x j).den) (mem_univ i)
  choose n hn using h
  refine ⟨q, prod_pos fun i _ => (x i).den_pos, fun i => (n i : ℤ) * (x i).num, fun i => ?_⟩
  rw [hn, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.den_mul_eq_num]
  ring

theorem uniform_nat (x : I → ℝ) : ∃ B : ℕ, ∀ i, x i ≤ B := by
  obtain ⟨B, hB⟩ := exists_nat_gt (∑ i, |x i|)
  exact ⟨B, fun i => (le_abs_self _).trans
    ((single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hB.le)⟩

section Field
variable {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
  [Algebra.IsSeparable ℚ E] [DecidableEq I] (σ : E →ₐ[ℚ] ℝ) (b : Basis I ℚ E)

/-- The coefficient of the dual action is the transposed coefficient. -/
theorem transpose_trace (x : E) (i j : I) :
    b.traceDual.repr (x * b.traceDual j) i = b.repr (x * b i) j := by
  rw [Basis.traceDual_repr_apply, traceForm_apply]
  have h := b.traceDual.traceDual_repr_apply (x * b i) j
  rw [Basis.traceDual_traceDual, traceForm_apply] at h
  rw [h, mul_right_comm]

omit [FiniteDimensional ℚ E] [Algebra.IsSeparable ℚ E] [DecidableEq I] in
private theorem scaled_expansion (x : E) (q : ℕ) (z : I → ℤ)
    (h : ∀ i, (z i : ℚ) = q * b.repr x i) :
    (q : ℝ) * σ x = ∑ i, (z i : ℝ) * σ (b i) := by
  have he := congrArg σ (b.sum_repr x)
  simp only [map_sum, map_smul, Rat.smul_def] at he
  rw [← he, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hz := congrArg (fun u : ℚ => (u : ℝ)) (h i)
  push_cast at hz
  rw [hz, mul_assoc]

omit [FiniteDimensional ℚ E] [Algebra.IsSeparable ℚ E] [DecidableEq I] in
private theorem unique_coords :
    Function.Injective (fun z : I ⊕ Empty → ℤ =>
      dot (Sum.elim (fun i => σ (b i)) Empty.elim) (fun k => (z k : ℝ))) := by
  intro x y e
  have he : (∑ i, (x (.inl i) : ℚ) • b i) = ∑ i, (y (.inl i) : ℚ) • b i := by
    apply σ.injective
    simp only [Algebra.smul_def, map_intCast, map_sum, map_mul]
    simpa [dot, Fintype.sum_sum_type, mul_comm] using e
  have h := Fintype.linearIndependent_iffₛ.mp b.linearIndependent _ _ he
  funext k
  cases k with
  | inl i => exact_mod_cast h i
  | inr i => exact i.elim

set_option maxHeartbeats 800000 in
theorem field_table (σ : E →ₐ[ℚ] ℝ) (a : R → J → E) (basis : Basis I ℚ E) :
    ∃ t : Table (fun r j => σ (a r j)) I I Empty, ∀ i, t.v i ≠ 0 := by
  let c := fun (p : R × I × J × I) => basis.repr (a p.1 p.2.2.1 * basis p.2.1) p.2.2.2
  obtain ⟨q, hq, z, hz⟩ := denominators c
  let A := fun r (k : I ⊕ Empty) j i =>
    Sum.elim (fun h => z (r,h,j,i)) Empty.elim k
  let v := fun h => (q : ℝ) * σ (basis h)
  obtain ⟨V, hv⟩ := uniform_nat (fun h => |v h|)
  obtain ⟨B, hb⟩ := uniform_nat (fun p : R × (I ⊕ Empty) =>
    ((∑ j, ∑ i, |A p.1 p.2 j i| : ℤ) : ℝ))
  have hq' : (q : ℝ) ≠ 0 := by positivity
  refine ⟨{ q := q, qne := hq', u := fun i => σ (basis i),
            y := fun i => σ (basis.traceDual i), v := v,
            basis := Sum.elim (fun i => σ (basis.traceDual i)) Empty.elim,
            A := A, synth := ?_, probe := ?_, unique := unique_coords σ basis.traceDual,
            B := B, V := V, bound := ?_, speed := hv }, ?_⟩
  · intro r j i
    have he := scaled_expansion σ basis.traceDual (a r j * basis.traceDual i) q
      (fun h => z (r,h,j,i)) (fun h => by rw [transpose_trace]; exact hz (r,h,j,i))
    rw [map_mul, ← mul_assoc] at he
    simpa [A, Fintype.sum_sum_type, mul_comm] using he
  · intro r h j
    have he := scaled_expansion σ basis (a r j * basis h) q
      (fun i => z (r,h,j,i)) (fun i => hz (r,h,j,i))
    rw [map_mul, mul_comm (σ (a r j)), ← mul_assoc] at he
    exact he.symm
  · intro r k
    have h := hb (r,k)
    dsimp only at h
    exact_mod_cast h
  · intro i
    exact mul_ne_zero hq' ((map_ne_zero_iff σ σ.injective).mpr (basis.ne_zero i))

end Field

/-- The extension and the integer table are chosen before the input scale. -/
theorem algebraic_table (a : R → J → ℝ) (ha : ∀ r j, IsAlgebraic ℚ (a r j)) :
    ∃ n : ℕ, ∃ t : Table a (Fin n) (Fin n) Empty, ∃ i, t.v i ≠ 0 := by
  let S := Set.range (fun p : R × J => a p.1 p.2)
  have : Finite S := (Set.finite_range (fun p : R × J => a p.1 p.2)).to_subtype
  let E := IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin (S := S) (by
      rintro _ ⟨⟨r,j⟩, rfl⟩
      exact (ha r j).isIntegral)
  let c : R → J → E := fun r j =>
    ⟨a r j, IntermediateField.subset_adjoin ℚ S (show a r j ∈ S from ⟨(r,j), rfl⟩)⟩
  obtain ⟨t, ht⟩ := field_table E.val c (Module.finBasis ℚ E)
  exact ⟨_, t, ⟨0, Module.finrank_pos⟩, ht _⟩

end Channel
end

/-! Simultaneous encoders on closed intervals. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Channel

variable {R J I H G : Type} [Fintype J] [Fintype I] [Fintype H] [Fintype G]
  {a : R → J → ℝ}

abbrev Window (N : ℕ) := ↥(Set.Icc (0 : ℝ) (N : ℝ))

def bins (a : R → J → ℝ) (N : ℕ) (r : R) (x : J → Window N) :=
  binOf (a r) (fun j => x j)

private lemma floor_measurable : Measurable (Int.floor : ℝ → ℤ) := by
  apply measurable_to_countable
  intro x
  rw [Int.preimage_floor_singleton]
  exact measurableSet_Ico

private theorem finite_floor (N : ℕ) (c : ℝ) :
    (Set.range (fun x : Window N => ⌊c * (x : ℝ)⌋)).Finite := by
  apply (Set.finite_Icc ⌊-(|c| * (N : ℝ))⌋ ⌊|c| * (N : ℝ)⌋).subset
  rintro _ ⟨x, rfl⟩
  have h : |c * (x : ℝ)| ≤ |c| * (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg x.property.1]
    exact mul_le_mul_of_nonneg_left x.property.2 (abs_nonneg c)
  exact ⟨Int.floor_mono (abs_le.mp h).1, Int.floor_mono (abs_le.mp h).2⟩

namespace Table
variable (t : Table a I H G)

theorem code_regular (N M : ℕ) (θ : ℝ) :
    Measurable (fun x : Window N => t.code M θ x) ∧
    (Set.range (fun x : Window N => t.code M θ x)).Finite := by
  let digit := fun i (x : Window N) => t.round θ x i
  let F := fun i (z : ℤ) => t.y i * ((z % (M : ℤ) : ℤ) : ℝ)
  constructor
  · exact Finset.measurable_sum (f := fun i => F i ∘ digit i) univ fun i _ =>
      (measurable_of_countable (F i)).comp
        (floor_measurable.comp (measurable_subtypeVal.const_mul (θ * t.u i)))
  · have h := finite_tuple digit (fun i => finite_floor N (θ * t.u i))
    apply (h.image (fun z => ∑ i, F i (z i))).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x,rfl⟩, rfl⟩

/-- With no boundary, use the unwrapped coordinates (Lean's z % 0 = z).
The same map on the real line works at all scales. -/
theorem no_boundary (s : Table a I H Empty) (h : H) (hv : s.v h ≠ 0) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ N, Encoding a (bins a N)
      (fun x : Window N => s.code 0 1 x) K C := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((s.radius : ℝ) / |s.v h|)
  refine ⟨(2*s.radius+1) ^ Fintype.card (H ⊕ Empty), 2*L+1,
    by positivity, by positivity, fun N => ?_⟩
  obtain ⟨hm,hf⟩ := s.code_regular N 0 1
  have diam (r : R) (x y : J → Window N)
      (e : output (a r) (fun u : Window N => s.code 0 1 u) x =
        output (a r) (fun u : Window N => s.code 0 1 u) y) :
      |bins a N r x - bins a N r y| ≤ (L : ℤ) := by
    let X := fun j => (x j : ℝ)
    let Y := fun j => (y j : ℝ)
    have he := s.collision 0 1 r X Y e (.inl h)
    rw [s.unwrapped, s.unwrapped] at he
    have hd := s.diff (θ := 1) (by simp) r h X Y
    rw [he, sub_self, Int.cast_zero, zero_sub, abs_neg, one_mul, abs_mul,
      ← Int.cast_abs] at hd
    have hb := (div_lt_iff₀ (abs_pos.mpr hv)).mp hL
    rw [mul_comm] at hb
    have hl := (mul_le_mul_iff_right₀ (abs_pos.mpr hv)).mp (hd.trans hb.le)
    change |binOf (a r) X - binOf (a r) Y| ≤ (L : ℤ)
    exact_mod_cast hl
  refine ⟨hm,hf,fun r => ?_,fun r => Choices.diameter (diam r),
    fun r x y e => lt_of_le_of_lt (diam r x y e) (by omega)⟩
  · have hfwd (k : H ⊕ Empty) :
        Choices (2*s.radius+1) (s.coord 0 1 r k) (binOf (a r)) := by
      cases k with
      | inl i =>
        apply Choices.diameter
        intro x y e
        rw [s.unwrapped, s.unwrapped]
        exact s.same_bin (θ := 1) (by simp) r i x y e
      | inr i => exact i.elim
    have hall := Choices.family (k := fun _ => 2*s.radius+1) hfwd
    rw [prod_const, card_univ] at hall
    exact (s.choices_output hall).comp (fun x : J → Window N => fun j => (x j : ℝ))

abbrev Dilation := ↥(Set.Icc (0 : ℝ) 1)

theorem bad_measurable (M : ℕ) (z : ℤ) :
    MeasurableSet {d : Dilation | t.bad M z d} := by
  let S := fun h (m : ℤ) => {d : Dilation |
    |(M : ℝ) * m - (d : ℝ) * t.v h * z| ≤ t.radius}
  have he : {d : Dilation | t.bad M z d} = ⋂ h, ⋃ m, S h m := by
    ext d
    simp [bad, S]
  rw [he]
  refine MeasurableSet.iInter fun h => MeasurableSet.iUnion fun m => ?_
  exact (isClosed_le (by fun_prop) (by fun_prop) :
    IsClosed {d : Dilation | |(M : ℝ) * m - (d : ℝ) * t.v h * z| ≤ t.radius}).measurableSet

variable [Fintype R]

/-- The analytic input is a small-box probability bound only for the
integer differences in the given finite set. -/
theorem simultaneous (μ : Measure Dilation) [IsProbabilityMeasure μ]
    (N M L n : ℕ) (hm : 0 < M) (far : Finset ℤ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (cover : ∀ r x y, (L : ℤ) < |bins a N r x - bins a N r y| →
      bins a N r x - bins a N r y ∈ far)
    (box : ∀ z ∈ far, μ.real {d : Dilation | t.bad M z d} ≤ ρ)
    (small : (far.card : ℝ) * ρ ^ n < 1) :
    ∃ f, Encoding a (bins a N) f (t.cost M ^ n) (2*L+1) := by
  have hd (d : Dilation) : |(d : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg d.property.1]
    exact d.property.2
  exact amplify μ a (bins a N) (fun d x => t.code M d x)
    (fun z => {d | t.bad M z d}) far L _ n ρ hρ
    (fun d => t.code_regular N M d)
    (fun d r => (t.forward hm (hd d) r).comp (fun x : J → Window N => fun j => (x j : ℝ)))
    cover (fun z hz => ⟨t.bad_measurable M z, box z hz⟩)
    (fun d r x y e => t.necessary hm (hd d) r
      (fun j => x j) (fun j => y j) e) small

end Table

/-- Uniform simultaneous encoding for every algebraic coefficient family.
Both cardinalities are bounded independently of N. -/
theorem algebraic_encoding [Fintype R] (a : R → J → ℝ)
    (ha : ∀ r j, IsAlgebraic ℚ (a r j)) :
    ∃ (f : ℝ → ℝ) (K C : ℕ), 0 < K ∧ 0 < C ∧
      ∀ N, Encoding a (bins a N) (fun x : Window N => f x) K C := by
  obtain ⟨n, t, i, hi⟩ := algebraic_table a ha
  exact ⟨t.code 0 1, Table.no_boundary t i hi⟩

end Channel
end

/-! Choosing the scale, counting possible differences, and charging bits. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Channel

variable {R J I H G : Type} [Fintype R] [Fintype J] [Fintype I] [Fintype H] [Fintype G]
  {a : R → J → ℝ}

/-- Uniform in the row, with the coefficient bound fixed before the scale. -/
theorem bin_bound (a : R → J → ℝ) :
    ∃ W : ℕ, ∀ (N : ℕ), 0 < N → ∀ r x, |bins a N r x| ≤ ((W*N : ℕ) : ℤ) := by
  obtain ⟨W, hW⟩ := exists_nat_gt ((∑ r, ∑ j, |a r j|) + 1)
  refine ⟨W, fun N hn r x => ?_⟩
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hr : (∑ j, |a r j|) + 1 ≤ (W : ℝ) :=
    (add_le_add (single_le_sum (f := fun r => ∑ j, |a r j|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ r)) le_rfl).trans hW.le
  let y := fun j => (x j : ℝ)
  have hd : |dot (a r) y| ≤ (∑ j, |a r j|) * (N : ℝ) := by
    rw [dot, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ y j from (x j).property.1)]
    exact mul_le_mul_of_nonneg_left (x j).property.2 (abs_nonneg _)
  have hw := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) N)
  change |⌊dot (a r) y⌋| ≤ _
  apply (Int.cast_le (R := ℝ)).mp
  rw [Int.cast_abs, abs_le]
  push_cast
  have he := abs_le.mp hd
  constructor <;> linarith [Int.floor_le (dot (a r) y), Int.lt_floor_add_one (dot (a r) y)]

private theorem interval_size (m : ℕ) :
    (Icc (-(m : ℤ)) (m : ℤ)).card = 2*m+1 := by
  rw [Int.card_Icc]
  omega

theorem bin_choices (a : R → J → ℝ) :
    ∃ U : ℕ, 0 < U ∧ ∀ n : ℕ, ∀ r, Choices (U * 2^n) (bins a (2^n) r) (fun _ => ()) := by
  obtain ⟨W, hw⟩ := bin_bound a
  refine ⟨2*W+1, by omega, fun n r _ => ?_⟩
  refine ⟨Icc (-((W*2^n : ℕ) : ℤ)) ((W*2^n : ℕ) : ℤ), ?_, fun x _ => ?_⟩
  · rw [interval_size, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity)) _
  · exact mem_Icc.mpr (abs_le.mp (hw _ (by positivity) r x))

/-- A far set of size O(2^n) simultaneously covers every pair in every row. -/
theorem far_sets (a : R → J → ℝ) :
    ∃ U : ℕ, ∀ n L : ℕ, ∃ s : Finset ℤ, s.card ≤ U * 2^n ∧
      (∀ z ∈ s, (L : ℤ) < |z|) ∧
      ∀ r x y, (L : ℤ) < |bins a (2^n) r x - bins a (2^n) r y| →
        bins a (2^n) r x - bins a (2^n) r y ∈ s := by
  obtain ⟨W, hw⟩ := bin_bound a
  refine ⟨2*(2*W)+1, fun n L => ?_⟩
  let m := 2*W*2^n
  refine ⟨(Icc (-(m : ℤ)) (m : ℤ)).filter (fun z => (L : ℤ) < |z|), ?_,
    fun _ hz => (mem_filter.mp hz).2, fun r x y e => mem_filter.mpr ⟨?_,e⟩⟩
  · refine (card_filter_le _ _).trans ?_
    rw [interval_size, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity)) _
  · rw [mem_Icc, ← abs_le]
    refine (abs_sub _ _).trans ((add_le_add (hw _ (by positivity) r x)
      (hw _ (by positivity) r y)).trans ?_)
    unfold m
    push_cast
    exact le_of_eq (by ring)

private theorem trial_budget {U n b Z : ℕ} (hb : 0 < b) (hn : U*b ≤ n)
    (hz : Z ≤ U*2^n) :
    (Z : ℝ) * ((2 : ℝ) ^ (b+1))⁻¹ ^ (n / b + 1) < 1 := by
  let s := n / b + 1
  have hs : U ≤ s := Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hb).mpr hn)
  have hp : U < 2^s := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hs)
  have h1 : Z < 2 ^ ((b+1)*s) := by
    have he : n ≤ b*s := (Nat.lt_mul_div_succ n hb).le
    rw [add_mul, one_mul, add_comm, pow_add]
    exact lt_of_le_of_lt hz (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hp (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)))
  rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), one_mul]
  exact_mod_cast h1

private theorem forward_budget {n b K : ℕ} (hn : b ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hk : (K : ℝ) ≤ (2 : ℝ) ^ (ε * b / 2)) :
    ((K ^ (n/b+1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ε * n) := by
  have h : b * (n / b + 1) ≤ 2*n := by
    rw [mul_add, mul_one]
    have := Nat.mul_div_le n b
    omega
  have h' : (b : ℝ) * ((n / b + 1 : ℕ) : ℝ) ≤ 2*n := by exact_mod_cast h
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg K) hk _).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [mul_le_mul_of_nonneg_left h' hε.le]

/-- Conditional version of Lemma 2 for general real rows. The hypotheses
are all independent of n. M, b and the table may depend on ε. -/
theorem Table.at_precision (t : Table a I H G)
    (μ : Measure Table.Dilation) [IsProbabilityMeasure μ]
    (M b L : ℕ) (hm : 0 < M) (hb : 0 < b) (ε : ℝ) (hε : 0 < ε)
    (rate : (t.cost M : ℝ) ≤ (2 : ℝ) ^ (ε * b / 2))
    (box : ∀ z : ℤ, (L : ℤ) < |z| →
      μ.real {d : Table.Dilation | t.bad M z d} ≤ ((2 : ℝ) ^ (b+1))⁻¹) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ (f : Window (2^n) → ℝ) (K : ℕ),
      0 < K ∧ (K : ℝ) ≤ (2 : ℝ) ^ (ε * n) ∧ Encoding a (bins a (2^n)) f K (2*L+1) := by
  obtain ⟨U, hu⟩ := far_sets a
  refine ⟨max b (U*b), fun n hn => ?_⟩
  obtain ⟨s, hs, hl, hc⟩ := hu n L
  obtain ⟨f,hf⟩ := t.simultaneous μ (2^n) M L (n/b+1) hm s _ (by positivity) hc
    (fun z hz => box z (hl z hz)) (trial_budget hb (max_le_iff.mp hn).2 hs)
  have hpos : 0 < t.cost M := by unfold Table.cost Table.insideCost; positivity
  exact ⟨f, _, pow_pos hpos _, forward_budget (max_le_iff.mp hn).1 hε rate, hf⟩

end Channel
end

/-! Finite output comparison, including the normalization term. -/
noncomputable section
open Real
namespace Channel

variable {R J Ω T X : Type} [Fintype R] [Fintype J] [Fintype Ω] [Fintype T]

omit [Fintype J] in
theorem Law.Independent.pack_users {U : Type} [Fintype U] {P : Law Ω}
    {z : Ω → U → T → J → X} (h : P.Independent z) (f : X → ℝ) (w : T → ℝ) :
    P.Independent (fun ω u j => dot w (fun t => f (z ω u t j))) :=
  h.local_map fun _ x j => dot w (fun t => f (x t j))

private theorem bits_dyadic (U n : ℕ) (hu : 0 < U) :
    Law.bits (U*2^n) = (n : ℝ) + Law.bits U := by
  unfold Law.bits
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity) (by positivity),
    log_pow, add_div, mul_div_cancel_right₀ _ hp.ne', add_comm]

/-- For algebraic coefficients, all constants are fixed before the precision,
sample space and block length. The weights may depend on the input alphabet,
and serve every receiver, row selection and probability law simultaneously. -/
theorem algebraic_comparison (a : R → J → ℝ) (ha : ∀ r j, IsAlgebraic ℚ (a r j)) :
    ∃ (f : ℝ → ℝ) (K C U : ℕ), 0 < K ∧ 0 < C ∧ 0 < U ∧
    ∀ n : ℕ, let g := fun x : Window (2^n) => f x
             Encoding a (bins a (2^n)) g K C ∧
             ∀ (Ω T : Type) [Fintype Ω] [Fintype T] (z : Ω → T → J → Window (2^n)),
             ∃ w : T → ℝ, ∀ P : Law Ω,
             (∀ (I : Type) [Fintype I] (total interf : I → R),
               P.H (grid (bins a (2^n)) z total) - P.H (grid (bins a (2^n)) z interf) ≤
               P.H (observed a (pack g w z) total) - P.H (observed a (pack g w z) interf) +
               (Fintype.card I : ℝ) * Fintype.card T * (Law.bits C + Law.bits K)) ∧
             (∀ r, P.H (fun ω => dot (a r) (pack g w z ω)) ≤
               Fintype.card T * ((n : ℝ) + Law.bits U + Law.bits K)) := by
  obtain ⟨f,K,C,hk,hc,h⟩ := algebraic_encoding a ha
  obtain ⟨U,hu,hb⟩ := bin_choices a
  refine ⟨f,K,C,U,hk,hc,hu,fun n => ⟨h _, ?_⟩⟩
  intro Ω T _ _ z
  obtain ⟨w,hw⟩ := (h (2^n)).converse hk hc z (by positivity : 0 < U * 2^n) (hb n)
  refine ⟨w,fun P => ⟨(hw P).1,fun r => ?_⟩⟩
  rw [← bits_dyadic U n hu]
  exact (hw P).2 r

end Channel
end

/-! The conditional entropy consequence for rows with a quantitative table. -/
noncomputable section
open MeasureTheory Real
namespace Channel

variable {R J I H G : Type} [Fintype R] [Fintype J] [Fintype I] [Fintype H] [Fintype G]
  {a : R → J → ℝ}

/-- From the two scale-independent numerical bounds to the finite part of (6).
The encoder is fixed before the block length, samples and probability law. -/
theorem Table.comparison (t : Table a I H G)
    (μ : Measure Table.Dilation) [IsProbabilityMeasure μ]
    (M b L : ℕ) (hm : 0 < M) (hb : 0 < b) (ε : ℝ) (hε : 0 < ε)
    (rate : (t.cost M : ℝ) ≤ (2 : ℝ) ^ (ε * b / 2))
    (box : ∀ z : ℤ, (L : ℤ) < |z| →
      μ.real {d : Table.Dilation | t.bad M z d} ≤ ((2 : ℝ) ^ (b+1))⁻¹) :
    ∃ n₀ U : ℕ, 0 < U ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (f : Window (2^n) → ℝ) (K : ℕ), 0 < K ∧ Law.bits K ≤ ε*n ∧
      Encoding a (bins a (2^n)) f K (2*L+1) ∧
      ∀ (Ω T : Type) [Fintype Ω] [Fintype T] (z : Ω → T → J → Window (2^n)),
      ∃ w : T → ℝ, ∀ P : Law Ω,
      (∀ (S : Type) [Fintype S] (total interf : S → R),
        P.H (grid (bins a (2^n)) z total) - P.H (grid (bins a (2^n)) z interf) ≤
        P.H (observed a (pack f w z) total) - P.H (observed a (pack f w z) interf) +
        (Fintype.card S : ℝ) * Fintype.card T * (Law.bits (2*L+1) + ε*n)) ∧
      (∀ r, P.H (fun ω => dot (a r) (pack f w z ω)) ≤
        Fintype.card T * ((n : ℝ) + Law.bits U + ε*n)) := by
  obtain ⟨n₀, h⟩ := t.at_precision μ M b L hm hb ε hε rate box
  obtain ⟨U,hu,hb'⟩ := bin_choices a
  refine ⟨n₀,U,hu,fun n hn => ?_⟩
  obtain ⟨f,K,hk,he,hf⟩ := h n hn
  have hk' : Law.bits K ≤ ε*n := by
    apply (div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    exact (le_rpow_iff_log_le (by positivity : (0 : ℝ) < K) (by norm_num : (0 : ℝ) < 2)).mp he
  refine ⟨f,K,hk,hk',hf,?_⟩
  intro Ω T _ _ z
  obtain ⟨w,hw⟩ := hf.converse hk (by positivity) z (by positivity : 0 < U * 2^n) (hb' n)
  refine ⟨w,fun P => ⟨?_,?_⟩⟩
  · intro S _ total interf
    exact ((hw P).1 S total interf).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hk') (by positivity)))
  · intro r
    rw [← bits_dyadic U n hu]
    exact ((hw P).2 r).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hk') (by positivity))

end Channel
end

#print axioms Channel.Law.H_tuple_le
#print axioms Channel.compress_time
#print axioms Channel.amplify
#print axioms Channel.Encoding.block
#print axioms Channel.Encoding.converse
#print axioms Channel.Law.Independent.local_map
#print axioms Channel.Table.interior
#print axioms Channel.Table.split_mod
#print axioms Channel.algebraic_table
#print axioms Channel.Table.forward
#print axioms Channel.Table.necessary
#print axioms Channel.algebraic_encoding
#print axioms Channel.Table.simultaneous
#print axioms Channel.Table.at_precision
#print axioms Channel.bin_choices
#print axioms Channel.algebraic_comparison
#print axioms Channel.Law.Independent.pack_users
#print axioms Channel.Table.comparison
