import Tables
import SmallBox

/-! Choose a table, frequency cube, modulus and cutoff before the precision.
Apply the finite repetition and entropy arguments to arbitrary real rows. -/
noncomputable section
namespace Channel
open MeasureTheory Real
attribute [local instance] Measure.Subtype.measureSpace dilation_probability

variable {R J I H G : Type} [Fintype J] [Fintype I] [Fintype H] [Fintype G]
  {a : R → J → ℝ} {ε : ℝ}

/-- Only the boundary contributes to the exponent of the modulus. -/
private theorem cost_scale (t : Table a I H G) (D k : ℕ) :
    t.cost (D * 2^k) ≤ t.cost D * 2^(k * Fintype.card G) := by
  unfold Table.cost
  rw [mul_assoc (t.insideCost ^ Fintype.card H), pow_mul, ← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [add_mul, one_mul, mul_right_comm D, mul_assoc 2 (D * t.B)]
  exact Nat.add_le_add_left (show 1 ≤ 2^k from Nat.succ_le_of_lt (by positivity)) _

private theorem scale_choice {h g C : ℕ} (hh : 0 < h) (hc : 0 < C) (he : 0 < ε)
    (hg : (g : ℝ) ≤ ε/4 * h) :
    ∃ k : ℕ, 0 < k ∧ (C : ℝ) * (2 : ℝ)^(k*g) ≤ (2 : ℝ)^(ε * ((k*h : ℕ) : ℝ) / 2) := by
  have hd : 0 < ε/4 * h := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (log C / log 2 / (ε/4 * h))
  have hk' : 0 < k := by
    have hc' : (1 : ℝ) ≤ C := by exact_mod_cast hc
    exact_mod_cast (show (0 : ℝ) < k from lt_of_le_of_lt
      (div_nonneg (div_nonneg (log_nonneg hc') (by positivity)) hd.le) hk)
  refine ⟨k,hk',?_⟩
  have hC : (C : ℝ) ≤ (2 : ℝ)^((k : ℝ) * (ε/4 * h)) := by
    apply (le_rpow_iff_log_le (by positivity) (by norm_num)).mpr
    exact ((div_lt_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp
      ((div_lt_iff₀ hd).mp hk)).le
  refine (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (2 : ℝ)^(k*g))).trans ?_
  rw [← Real.rpow_natCast (2 : ℝ) (k*g), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) k)]

private theorem box_budget {h : ℕ} (hh : 0 < h) (k : ℕ) :
    8 / (((2^(k+4) : ℕ) : ℝ)^h) ≤ ((2 : ℝ)^(k*h+1))⁻¹ := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show (8 : ℝ) = 2^3 by norm_num, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  rw [add_mul]
  omega

theorem Table.parameters (t : Table a I H G)
    (hv : LinearIndependent ℚ t.v) (hh : 0 < Fintype.card H)
    (he : 0 < ε) (hg : (Fintype.card G : ℝ) ≤ ε/4 * Fintype.card H) :
    ∃ M b L : ℕ, 0 < M ∧ 0 < b ∧ (t.cost M : ℝ) ≤ (2 : ℝ) ^ (ε * b / 2) ∧
      ∀ z : ℤ, (L : ℤ) < |z| →
        volume.real {d : Table.Dilation | t.bad M z d} ≤ ((2 : ℝ) ^ (b+1))⁻¹ := by
  obtain ⟨D,hD⟩ := exists_nat_gt
    ((Fintype.card H : ℝ) * t.radius * (2 * π))
  have hd : 0 < D := by
    exact_mod_cast (lt_of_le_of_lt (by positivity) hD : (0 : ℝ) < D)
  have hc : 0 < t.cost (D * 2^4) := by
    unfold Table.cost Table.insideCost
    positivity
  obtain ⟨k,hk,hr⟩ := scale_choice hh hc he hg
  let M := D * 2^(k+4)
  have hm : 0 < M := by unfold M; positivity
  have hs : (Fintype.card H : ℝ) * (((2^(k+4) : ℕ) : ℝ) * t.radius) * (2 * π) ≤ M := by
    unfold M
    rw [Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg _))
    ring
  obtain ⟨L,hL⟩ := t.small_box hv (by positivity) hm hs
  refine ⟨M,k * Fintype.card H,L,hm,Nat.mul_pos hk hh,?_,
    fun z hz => (hL z hz).trans (box_budget hh k)⟩
  apply le_trans _ hr
  have eq : M = D * 2^4 * 2^k := by unfold M; rw [add_comm k, pow_add, mul_assoc]
  rw [eq]
  exact_mod_cast cost_scale t (D * 2^4) k

variable [Fintype R]

/-- Lemma 2. A single finite-valued Borel encoder for each sufficiently large
precision. Its inverse bin diameter is bounded independently of precision. -/
theorem real_encoding (a : R → J → ℝ) (he : 0 < ε) :
    ∃ C n₀ : ℕ, 0 < C ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (f : Window (2^n) → ℝ) (K : ℕ),
      0 < K ∧ (K : ℝ) ≤ (2 : ℝ) ^ (ε * n) ∧ Encoding a (bins a (2^n)) f K C := by
  obtain ⟨I,H,G,fi,fh,fg,t,hv,hh,hg⟩ := real_table a (show 0 < ε/4 by positivity)
  obtain ⟨M,b,L,hm,hb,hr,hp⟩ := t.parameters hv hh he hg
  obtain ⟨n₀,h⟩ := t.at_precision volume M b L hm hb ε he hr hp
  exact ⟨2*L+1,n₀,by positivity,h⟩

/-- Finite entropy comparison for a common encoder and common time weights.
The rows, their groupings, uses and input scalars need no independence. -/
theorem real_comparison (a : R → J → ℝ) (he : 0 < ε) :
    ∃ C n₀ U : ℕ, 0 < C ∧ 0 < U ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (f : Window (2^n) → ℝ) (K : ℕ), 0 < K ∧ Law.bits K ≤ ε*n ∧
      Encoding a (bins a (2^n)) f K C ∧
      ∀ (Ω T : Type) [Fintype Ω] [Fintype T] (z : Ω → T → J → Window (2^n)),
      ∃ w : T → ℝ, ∀ P : Law Ω,
      (∀ (S : Type) [Fintype S] (total interf : S → R),
        P.H (grid (bins a (2^n)) z total) - P.H (grid (bins a (2^n)) z interf) ≤
        P.H (observed a (pack f w z) total) - P.H (observed a (pack f w z) interf) +
        (Fintype.card S : ℝ) * Fintype.card T * (Law.bits C + ε*n)) ∧
      (∀ r, P.H (fun ω => dot (a r) (pack f w z ω)) ≤
        Fintype.card T * ((n : ℝ) + Law.bits U + ε*n)) := by
  obtain ⟨I,H,G,fi,fh,fg,t,hv,hh,hg⟩ := real_table a (show 0 < ε/4 by positivity)
  obtain ⟨M,b,L,hm,hb,hr,hp⟩ := t.parameters hv hh he hg
  obtain ⟨n₀,U,hu,h⟩ := t.comparison volume M b L hm hb ε he hr hp
  exact ⟨2*L+1,n₀,U,by positivity,hu,h⟩

end Channel

#print axioms Channel.Table.parameters
#print axioms Channel.real_encoding
#print axioms Channel.real_comparison
