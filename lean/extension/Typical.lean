import Mixture

noncomputable section
namespace Channel.Law
open Finset Real Filter
open scoped Classical

variable {Ω A : Type} [Fintype Ω] (P : Law Ω)

def iid (k : ℕ) := productLaw (fun _ : Fin k => P)

theorem iid_mass (k : ℕ) (f : Ω → A) (y : Fin k → A) :
    (P.iid k).mass (fun x j => f (x j)) y = ∏ j, P.mass f (y j) := by
  simp only [mass,sum_filter]
  rw [Fintype.prod_sum (fun i x => if f x = y i then P.w x else 0)]
  refine sum_congr rfl fun x _ => ?_
  split
  next he =>
    rw [← he]
    simp [iid,productLaw]
  next he =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp he
    symm
    apply prod_eq_zero (mem_univ j)
    simp [hj]

theorem iid_variance (k : ℕ) (f : Ω → ℝ) (hf : ∑ x, P.w x * f x = 0) :
    ∑ x, (P.iid k).w x * (∑ j, f (x j))^2 =
      k * ∑ x, P.w x * (f x)^2 := by
  let Q := P.iid k
  have h (i j : Fin k) : ∑ x, Q.w x * (f (x i) * f (x j)) =
      if j = i then ∑ a, P.w a * f a ^ 2 else 0 := by
    split
    next he =>
      subst j
      simp only [sq]
      exact productLaw_marginal (fun _ : Fin k => P) i (fun a => f a * f a)
    next he =>
      have he' := productLaw_split (fun _ : Fin k => P) i f (fun x => f (x j))
        (fun _ _ ha => congrArg _ (ha j he))
      dsimp only at he'
      rw [productLaw_marginal, hf,zero_mul] at he'
      exact he'
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  have ht (i : Fin k) : (∑ x, ∑ j, Q.w x * (f (x j) * f (x i))) =
      ∑ a, P.w a * f a ^ 2 := by rw [sum_comm]; simp [h]
  change ∑ i, ∑ x, ∑ j, Q.w x * (f (x j) * f (x i)) = _
  simp only [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq,mul_sum]

def surprise (f : Ω → A) (x : Ω) := -log (P.mass f (f x))/log 2

theorem centered (f : Ω → A) : ∑ x, P.w x * (P.surprise f x - P.H f) = 0 := by
  simp only [surprise,mul_sub,sum_sub_distrib,← mul_div_assoc,mul_neg,sum_neg_distrib,
    ← sum_div,← sum_mul,P.total,one_mul,H,sub_self]

theorem typical (f : Ω → A) {D δ η : ℝ} (hd : P.H f ≤ D) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∃ s : Finset (Fin k → A),
      (s.card : ℝ) ≤ (2:ℝ)^((k:ℝ)*(D+δ)) ∧
      (∀ y ∈ s, ∃ x : Fin k → Ω, (fun j => f (x j)) = y) ∧
      (∑ x, (P.iid k).w x * (if (fun j => f (x j)) ∈ s then 0 else 1)) ≤ η := by
  let g := fun x => P.surprise f x - P.H f
  let V := ∑ x, P.w x * g x^2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (V / (δ^2 * η))),eventually_gt_atTop 0] with k hk hk'
  let Q := P.iid k
  let F := fun (x : Fin k → Ω) j => f (x j)
  let R : ℝ := (2:ℝ)^((k:ℝ)*(D+δ))
  have hr : 0 < R := by unfold R; positivity
  let s := (univ.image F).filter (fun y => R⁻¹ ≤ Q.mass F y)
  refine ⟨s,?_,?_,?_⟩
  · have ht : ∑ y ∈ univ.image F, Q.mass F y = 1 := by
      convert Q.mass_total F using 2
      congr 1
      exact Subsingleton.elim _ _
    have ha : ∑ _y ∈ s, R⁻¹ ≤ 1 :=
      (sum_le_sum (fun y hy => (mem_filter.mp hy).2)).trans
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun y _ _ => sum_nonneg fun x _ => Q.nonneg x)).trans_eq ht)
    rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one hr] at ha
    exact ha
  · intro y hy
    obtain ⟨x,_,hx⟩ := mem_image.mp (mem_filter.mp hy).1
    exact ⟨x,hx⟩
  · have h (x : Fin k → Ω) (hx : 0 < Q.w x) (hy : F x ∉ s) :
        (k:ℝ)*δ ≤ ∑ j, g (x j) := by
      have hb : Q.mass F (F x) < R⁻¹ := lt_of_not_ge fun e =>
        hy (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),e⟩)
      have hm := hx.trans_le (Q.mass_ge F x)
      have ht := log_lt_log hm hb
      have he : Q.mass F (F x) = ∏ j, P.mass f (f (x j)) := P.iid_mass k f (F x)
      rw [he,log_prod (fun j hj => fun e => hm.ne' (he.trans (prod_eq_zero hj e))),
        log_inv,log_rpow (by norm_num : (0:ℝ) < 2)] at ht
      simp only [g,surprise,sum_sub_distrib,← sum_div,sum_neg_distrib,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hd
        (show 0 ≤ k * log 2 by positivity)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((k:ℝ)*δ)^2 by positivity)
    rw [mul_sum]
    refine le_trans (b := ∑ x, Q.w x * (∑ j, g (x j))^2) (sum_le_sum ?_) ?_
    · intro x _
      change _ * (Q.w x * (if F x ∈ s then 0 else 1)) ≤ _
      rcases (Q.nonneg x).eq_or_lt with e|e
      · simp [← e]
      split
      · simp only [mul_zero]
        exact mul_nonneg e.le (sq_nonneg _)
      next hy =>
        rw [mul_one,mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h x e hy) 2) e.le
    rw [show Q = P.iid k from rfl, P.iid_variance k g (P.centered f)]
    have t : V ≤ k * (δ^2 * η) := (div_le_iff₀ (by positivity)).mp hk
    exact (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg k)).trans_eq (by ring)

end Channel.Law
#print axioms Channel.Law.typical
