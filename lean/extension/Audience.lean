import Channel

noncomputable section
namespace Channel.Law
open Real Finset
open scoped Classical
variable {Ω A B I : Type} [Fintype Ω] [Fintype I] (P : Law Ω)

theorem mass_ge (f : Ω → A) (x : Ω) : P.w x ≤ P.mass f (f x) :=
  single_le_sum (f := P.w) (fun y _ => P.nonneg y) (by simp)

theorem mass_total (f : Ω → A) : ∑ a ∈ univ.image f, P.mass f a = 1 := by
  unfold mass
  rw [sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx), P.total]

theorem H_pos (f : Ω → A) : 0 ≤ P.H f := by
  have h := P.H_le (k := 1) (by decide) (g := f) (f := fun _ => ())
    (fun _ => ⟨{()}, by simp, by simp⟩)
  simpa [bits, P.H_const] using h

theorem H_mono {f : Ω → A} {g : Ω → B} (h : ∀ x y, g x = g y → f x = f y) :
    P.H f ≤ P.H g := by
  have t : Choices 1 f g := by
    intro b
    by_cases e : ∃ x, g x = b
    · obtain ⟨x,rfl⟩ := e
      exact ⟨{f x},by simp,fun y hy => mem_singleton.mpr (h y x hy)⟩
    exact ⟨∅,by simp,fun y hy => (e ⟨y,hy⟩).elim⟩
  simpa [bits] using P.H_le (by decide) t

/-- Gibbs bound on the actual support. -/
theorem cross (f : Ω → A) (q : A → ℝ)
    (hq : ∀ a, 0 ≤ q a) (ht : ∑ a ∈ univ.image f, q a ≤ 1)
    (hp : ∀ x, 0 < P.w x → 0 < q (f x)) :
    P.H f ≤ -(∑ x, P.w x * log (q (f x))) / log 2 := by
  have hb : ∑ x, P.w x * (log (q (f x)) - log (P.mass f (f x)) + 1) ≤ 1 := by
    rw [← sum_fiberwise_of_maps_to (t := univ.image f) (fun x hx => mem_image_of_mem f hx)]
    refine le_trans (sum_le_sum ?_) ht
    intro a ha
    rw [show (∑ x with f x = a, P.w x * (log (q (f x)) - log (P.mass f (f x)) + 1)) =
      P.mass f a * (log (q a) - log (P.mass f a) + 1) by
        conv_rhs => lhs; unfold mass
        rw [sum_mul]
        exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]]
    by_cases h : ∃ x, f x = a ∧ 0 < P.w x
    · obtain ⟨x,rfl,hx⟩ := h
      have hm := hx.trans_le (P.mass_ge f x)
      have he := log_le_sub_one_of_pos (div_pos (hp x hx) hm)
      rw [log_div (hp x hx).ne' hm.ne'] at he
      exact (mul_le_mul_of_nonneg_left (by linarith : _ ≤ q (f x) / P.mass f (f x))
        hm.le).trans_eq (mul_div_cancel₀ _ hm.ne')
    have hz : P.mass f a = 0 := sum_eq_zero fun x hx =>
      le_antisymm (le_of_not_gt fun e => h ⟨x,(mem_filter.mp hx).2,e⟩) (P.nonneg x)
    rw [hz, zero_mul]
    exact hq _
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, P.total] at hb
  exact div_le_div_of_nonneg_right (by linarith) (log_pos (by norm_num : (1:ℝ) < 2)).le

theorem H_pair (f : Ω → A) (g : Ω → B) :
    P.H (fun x => (f x,g x)) ≤ P.H f + P.H g := by
  let q := fun p : A × B => P.mass f p.1 * P.mass g p.2
  have hn (p) : 0 ≤ q p := mul_nonneg (sum_nonneg fun x _ => P.nonneg x)
    (sum_nonneg fun x _ => P.nonneg x)
  have ht : ∑ a ∈ univ.image (fun x => (f x,g x)), q a ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (t := (univ.image f) ×ˢ (univ.image g))
      ?_ (fun p _ _ => hn p)).trans ?_
    · rintro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
    rw [sum_product]
    simp only [q, ← mul_sum, P.mass_total, mul_one, le_refl]
  refine (P.cross _ q hn (by convert ht using 2; congr 1; exact Subsingleton.elim _ _) (fun x hx =>
    mul_pos (hx.trans_le (P.mass_ge f x)) (hx.trans_le (P.mass_ge g x)))).trans_eq ?_
  unfold H
  rw [← add_div, ← neg_add, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rcases (P.nonneg x).eq_or_lt with e|e
  · rw [← e]; simp
  simp only [q, log_mul (e.trans_le (P.mass_ge f x)).ne' (e.trans_le (P.mass_ge g x)).ne', mul_add]

theorem H_joint (f : Ω → I → A) :
    P.H f ≤ ∑ i, P.H (fun x => f x i) := by
  let g := fun (s : Finset I) x i => if i ∈ s then some (f x i) else none
  suffices h : ∀ s : Finset I, P.H (g s) ≤ ∑ i ∈ s, P.H (fun x => f x i) from
    (P.H_mono (g := g univ) (fun x y he => funext fun i => by
      simpa [g] using congrFun he i)).trans (h univ)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa [P.H_const] using P.H_mono (f := g ∅) (g := fun _ => ()) (by simp [g])
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine le_trans (P.H_mono ?_) ((P.H_pair (fun x => f x i) (g s)).trans (add_le_add le_rfl ih))
    intro x y e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    funext j
    by_cases h : j = i
    · simp [g,h,e₁]
    simpa [g,h] using congrFun e₂ j

end Channel.Law
