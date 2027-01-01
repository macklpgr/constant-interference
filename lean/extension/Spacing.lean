import Typical

noncomputable section
namespace Channel
open Real Finset Filter
open scoped Classical

def hit (p : Prop) : ℝ := if p then 1 else 0
theorem hit_pos (p : Prop) : 0 ≤ hit p := by unfold hit; split <;> norm_num

theorem hit_union {A : Type} (s : Finset A) (f : A → Prop) :
    hit (∃ a ∈ s, f a) ≤ ∑ a ∈ s, hit (f a) := by
  by_cases e : ∃ a ∈ s, f a
  · have h : hit (∃ a ∈ s, f a) = 1 := by simp [hit,e]
    obtain ⟨a,ha,hf⟩ := e
    rw [h, ← show hit (f a) = 1 by simp [hit,hf]]
    exact single_le_sum (f := fun a => hit (f a)) (fun _ _ => hit_pos _) ha
  rw [show hit (∃ a ∈ s, f a) = 0 by simp [hit,e]]
  exact sum_nonneg fun _ _ => hit_pos _

variable {k N : ℕ}

abbrev Trial (k N : ℕ) := Fin k → Fin N

theorem slice (j : Fin k) (E : Trial k N → Prop)
    (h : ∀ a : Trial k N, ∀ z w, E (Function.update a j z) →
      E (Function.update a j w) → z = w) :
    (N:ℝ) * ∑ a, hit (E a) ≤ Fintype.card (Trial k N) := by
  let T := Trial k N × Fin N
  let e : T → T := fun p => (Function.update p.1 j p.2,p.1 j)
  have hi : Function.Involutive e := fun p => by simp [e]
  have hh := Equiv.sum_comp hi.toPerm (fun p : T => hit (E p.1))
  change (∑ p : T, hit (E (Function.update p.1 j p.2))) = ∑ p : T, hit (E p.1) at hh
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hh
  rw [← hh]
  refine le_trans (b := ∑ _a : Trial k N, (1:ℝ)) (sum_le_sum ?_) (by simp)
  intro a _
  by_cases ha : ∃ z, E (Function.update a j z)
  · obtain ⟨z,hz⟩ := ha
    rw [sum_eq_single z]
    · simp [hit,hz]
    · intro w _ hw
      simp [hit, show ¬ E (Function.update a j w) from fun he => hw (h a _ _ he hz)]
    simp
  push Not at ha
  simp [hit,ha]

def weight (b : ℝ) (a : Trial k N) (j : Fin k) := b * (a j).val

def close (b L : ℝ) (a : Trial k N) (x y : Fin k → ℝ) :=
  x ≠ y ∧ |dot (weight b a) x - dot (weight b a) y| ≤ 2 * L

theorem single_collision (N : ℕ) (b L : ℝ) (x y : Fin k → ℝ)
    (hg : ∀ j, x j ≠ y j → 4 * L < |b * (x j - y j)|) :
    (N:ℝ) * ∑ a : Trial k N, hit (close b L a x y) ≤ Fintype.card (Trial k N) := by
  by_cases h : x = y
  · simp [close,h,hit]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  refine slice j _ ?_
  intro a z w hz hw
  let F := fun z => dot (weight b (Function.update a j z)) x -
    dot (weight b (Function.update a j z)) y
  have he : F z - F w = ((z.val:ℝ)-w.val)*(b*(x j-y j)) := by
    unfold F dot
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,sum_eq_single j]
    · simp [weight]; ring
    · intro i _ hi
      simp [weight,hi]
    simp
  have hb : |F z - F w| ≤ 4 * L :=
    (abs_sub _ _).trans (by linarith only [show |F z| ≤ 2*L from hz.2,show |F w| ≤ 2*L from hw.2])
  rw [he,abs_mul] at hb
  by_contra hzw
  have hv : (1:ℝ) ≤ |(z.val:ℝ)-w.val| := by
    rcases lt_or_gt_of_ne hzw with e|e
    · have t : (z.val:ℝ) + 1 ≤ w.val := by exact_mod_cast (show z.val+1 ≤ w.val from e)
      linarith [neg_le_abs ((z.val:ℝ)-w.val)]
    have t : (w.val:ℝ) + 1 ≤ z.val := by exact_mod_cast (show w.val+1 ≤ z.val from e)
    linarith [le_abs_self ((z.val:ℝ)-w.val)]
  exact (hg j hj).not_ge ((le_mul_of_one_le_left (abs_nonneg _) hv).trans hb)

variable {Ω R : Type} [Fintype Ω] [Fintype R]

theorem grid_choice (P : Law Ω) (u : R → Ω → Fin k → ℝ)
    (s : R → Finset (Fin k → ℝ)) {b L η : ℝ} (hn : 0 < N)
    (hcard : ∀ l, ((s l).card : ℝ) ≤ N * η)
    (hgap : ∀ l x, ∀ y ∈ s l, ∀ j, u l x j ≠ y j → 4 * L < |b * (u l x j - y j)|)
    (ht : ∀ l, ∑ x, P.w x * (if u l x ∈ s l then 0 else 1) ≤ η) :
    ∃ a : Trial k N, ∃ G : Ω → Prop, (∑ x, P.w x * hit (¬G x)) ≤ Fintype.card R * (η + η) ∧
      ∀ x y, G x → G y → ∀ l, u l x ≠ u l y →
        2*L < |dot (weight b a) (u l x) - dot (weight b a) (u l y)| := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let T : ℝ := Fintype.card (Trial k N)
  let bad := fun (a : Trial k N) x l => ∃ y ∈ s l, close b L a (u l x) y
  have hb (x l) : ∑ a, hit (bad a x l) ≤ T * η := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < N)
    refine (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun a _ => hit_union (s l) (close b L a (u l x)))) (by positivity)).trans ?_
    rw [sum_comm,mul_sum]
    refine (sum_le_sum (fun y hy => single_collision N b L _ _ (hgap l x y hy))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hT : 0 ≤ T := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right (hcard l) hT).trans_eq (by unfold T; ring)
  let G (a : Trial k N) x := ∀ l, u l x ∈ s l ∧ ¬ bad a x l
  let loss (a : Trial k N) x l := (if u l x ∈ s l then (0:ℝ) else 1) + hit (bad a x l)
  have hp (a x) : hit (¬G a x) ≤ ∑ l, loss a x l := by
    have h (l) : 0 ≤ loss a x l := add_nonneg (by split <;> norm_num) (hit_pos _)
    by_cases e : G a x
    · simpa [hit,e] using sum_nonneg (s := univ) (fun l _ => h l)
    have he : hit (¬G a x) = 1 := by simp [hit,e]
    unfold G at e
    push Not at e
    obtain ⟨l,hl⟩ := e
    rw [he]
    refine le_trans ?_ (single_le_sum (f := loss a x) (fun j _ => h j) (mem_univ l))
    by_cases h' : u l x ∈ s l
    · simp [loss,h',hit,hl h']
    simpa [loss,h'] using hit_pos (bad a x l)
  have hrow (l) : ∑ x, P.w x * ∑ a, loss a x l ≤ T * (η + η) := by
    unfold loss
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add]
    apply add_le_add
    · simp_rw [mul_left_comm (P.w _) (Fintype.card (Trial k N) : ℝ)]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ht l) (Nat.cast_nonneg _)
    · exact (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hb x l) (P.nonneg x))).trans_eq
        (by rw [← sum_mul,P.total,one_mul])
  have hall : ∑ a, ∑ x, P.w x * hit (¬G a x) ≤
      ∑ _a : Trial k N, (Fintype.card R : ℝ) * (η+η) := by
    refine (sum_le_sum (fun a _ => sum_le_sum
      (fun x _ => mul_le_mul_of_nonneg_left (hp a x) (P.nonneg x)))).trans ?_
    simp only [mul_sum]
    rw [sum_comm]
    conv_lhs =>
      arg 2
      ext x
      rw [sum_comm]
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine (sum_le_sum (fun l _ => hrow l)).trans_eq ?_
    rw [sum_const,sum_const,card_univ,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hall
  refine ⟨a,G a,ha,?_⟩
  intro x y hx hy l hxy
  exact lt_of_not_ge fun hle => (hx l).2 ⟨_,(hy l).1,hxy,hle⟩

private theorem growth {δ C : ℝ} (hd : 0 < δ) (hc : 0 < C) :
    ∀ᶠ k : ℕ in atTop, k * C ≤ (2:ℝ)^((k:ℝ)*δ) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1
    (one_lt_rpow (by norm_num : (1:ℝ) < 2) hd)
  filter_upwards [h.eventually (gt_mem_nhds (inv_pos.mpr hc))] with k hk
  rw [mul_comm (k:ℝ) δ,rpow_mul_natCast (by norm_num)]
  simp only [pow_one] at hk
  exact (le_div_iff₀ hc).mp (by
    rw [div_eq_mul_inv,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hk.le)

variable {I : Type} [Fintype I] {s r : I → ℕ}
namespace Source
variable (w : Source s) (a : Gains s r)

def transmit (t : Fin k → ℝ) (i : I) (m : Fin k → w.alphabet i) (j : Fin (s i)) :=
  dot t (fun l => w.send i (m l) j)

def word (l : Ports r) (x : Fin k → w.Space) (j : Fin k) := w.scalar a l (x j)

theorem spaced {δ η L : ℝ} (hd : 0 < δ) (he : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∃ (t : Fin k → ℝ) (G : (Fin k → w.Space) → Prop),
      (∀ i m, ∑ j, (w.transmit t i m j)^2 ≤ ((2:ℝ)^((k:ℝ)*(w.peak a+2*δ)))^2) ∧
      (∑ x, (w.law.iid k).w x * hit (¬G x)) ≤ η ∧
      ∀ x y, G x → G y → ∀ l, w.word a l x ≠ w.word a l y →
        2*L < |dot t (w.word a l x) - dot t (w.word a l y)| := by
  let ε := η / (2 * (Fintype.card (Ports r) + 1 : ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨b₀,hb⟩ := uniform_nat (fun p : Ports r × w.Space × w.Space =>
    4 * L / |w.scalar a p.1 p.2.1 - w.scalar a p.1 p.2.2|)
  let b : ℝ := b₀ + 1
  have hb' : 0 < b := by unfold b; positivity
  obtain ⟨B₀,hB⟩ := uniform_nat (fun p : (Σ i, w.alphabet i × Fin (s i)) =>
    |w.send p.1 p.2.1 p.2.2|)
  let B : ℝ := B₀ + 1
  have hB' : 0 < B := by unfold B; positivity
  obtain ⟨M,hM⟩ := uniform_nat (fun i => (s i:ℝ))
  let C := ((M:ℝ)+1) * b * B * (ε⁻¹+1)
  have hc : 0 < C := by unfold C; positivity
  have htyp : ∀ᶠ k : ℕ in atTop, ∀ l : Ports r, ∃ S : Finset (Fin k → ℝ),
      (S.card:ℝ) ≤ (2:ℝ)^((k:ℝ)*(w.peak a+δ)) ∧
      (∀ y ∈ S, ∃ x : Fin k → w.Space, w.word a l x = y) ∧
      (∑ x, (w.law.iid k).w x * (if w.word a l x ∈ S then 0 else 1)) ≤ ε := by
    apply eventually_all.mpr
    intro l
    apply w.law.typical (w.scalar a l) _ hd hε
    unfold peak
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨l,mem_univ _,rfl⟩)
  filter_upwards [htyp,growth hd hc] with k ht hg
  choose S hs hm ht' using ht
  let R := (2:ℝ)^((k:ℝ)*(w.peak a+δ))
  have hr : 1 ≤ R := one_le_rpow (by norm_num)
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (w.peak_pos a) hd.le))
  have hr' : 0 < R := by linarith
  let N := ⌈R/ε⌉₊
  have hn : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hn' : (N:ℝ) ≤ (ε⁻¹+1)*R := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ R/ε)).le.trans ?_
    rw [div_eq_mul_inv]; linarith
  have hcard (l) : ((S l).card : ℝ) ≤ N * ε :=
    (hs l).trans ((div_le_iff₀ hε).mp (Nat.le_ceil _))
  obtain ⟨z,G,hG,hsep⟩ := grid_choice (w.law.iid k) (w.word a) S
    (b := b) (L := L) hn hcard (by
      intro l x y hy j hj
      obtain ⟨u,rfl⟩ := hm l y hy
      rw [abs_mul,abs_of_pos hb']
      have t : 4 * L / |w.word a l x j - w.word a l u j| ≤ b₀ := hb (l,x j,u j)
      exact (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hj))).mp
        (t.trans_lt (by unfold b; linarith))) ht'
  refine ⟨weight b z,G,?_,hG.trans ?_,hsep⟩
  · intro i m
    let F : ℝ := (k:ℝ) * (b * N * B)
    have hF : 0 ≤ F := by unfold F; positivity
    have hcoord (j) : |w.transmit (weight b z) i m j| ≤ F := by
      refine (abs_sum_le_sum_abs (fun l => weight b z l * w.send i (m l) j) univ).trans ?_
      suffices h : ∀ l : Fin k, |weight b z l * w.send i (m l) j| ≤ b * N * B by
        simpa [F] using sum_le_sum (s := univ) (fun l _ => h l)
      intro l
      rw [abs_mul,weight,abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast (z l).isLt.le) hb'.le)
        ((hB ⟨i,m l,j⟩).trans (by unfold B; linarith)) (abs_nonneg _) (by positivity)
    have hh : ((M:ℝ)+1)*F ≤ (2:ℝ)^((k:ℝ)*(w.peak a+2*δ)) := by
      rw [show (k:ℝ)*(w.peak a+2*δ) = k*δ + k*(w.peak a+δ) by ring,
        rpow_add (by norm_num : (0:ℝ) < 2)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hg hr'.le)
      unfold F C
      linarith only [mul_le_mul_of_nonneg_left hn'
        (show 0 ≤ ((M:ℝ)+1)*k*b*B by positivity)]
    have hm' : (s i:ℝ) ≤ ((M:ℝ)+1)^2 := by nlinarith [hM i]
    refine (sum_le_sum (s := univ) (fun j _ => sq_le_sq.mpr
      ((hcoord j).trans (le_abs_self F)))).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hm' (sq_nonneg F)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hh _
  · have h := div_mul_cancel₀ η (by positivity : (2:ℝ)*(Fintype.card (Ports r)+1) ≠ 0)
    change ε * _ = _ at h
    linarith

end Source
end Channel

#print axioms Channel.Source.spaced
