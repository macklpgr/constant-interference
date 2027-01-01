import Book

/-! Finite expectations, product moments and the second moment of a
centered sum under independent repetitions. -/
noncomputable section
namespace Channel.Coding
open Finset
open scoped Classical
variable {Ω A B D : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype D]

def avg (P : Law Ω) (f : Ω → ℝ) := ∑ x, P.w x * f x

theorem avg_mono (P : Law Ω) {f g : Ω → ℝ}
    (h : ∀ x, 0 < P.w x → f x ≤ g x) : avg P f ≤ avg P g := by
  apply sum_le_sum
  intro x _
  rcases (P.nonneg x).eq_or_lt with e|e
  · rw [← e, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h _ e) e.le

theorem avg_const (P : Law Ω) (c : ℝ) : avg P (fun _ => c) = c := by
  simp only [avg, ← sum_mul, P.total, one_mul]

theorem avg_add (P : Law Ω) (f g : Ω → ℝ) :
    avg P (fun x => f x + g x) = avg P f + avg P g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (P : Law Ω) (f g : Ω → ℝ) :
    avg P (fun x => f x - g x) = avg P f - avg P g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_scale (P : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    avg P (fun x => c * f x) = c * avg P f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem avg_div (P : Law Ω) (f : Ω → ℝ) (c : ℝ) :
    avg P (fun x => f x / c) = avg P f / c := by
  simp only [avg,div_eq_mul_inv,← mul_assoc,← sum_mul]

omit [Fintype D] in
theorem avg_sum (P : Law Ω) (s : Finset D) (f : Ω → D → ℝ) :
    avg P (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, avg P (fun x => f x i) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem avg_comp (P : Law Ω) (u : Ω → A) (f : A → ℝ) :
    avg P (fun x => f (u x)) = ∑ a, P.mass u a * f a := by
  unfold Law.mass
  simp only [sum_filter,sum_mul]
  rw [sum_comm (s := (univ : Finset A))]
  apply sum_congr rfl
  intro x _
  simp [ite_mul]

theorem avg_lt_exists (P : Law Ω) {f : Ω → ℝ} {c : ℝ} (h : avg P f < c) :
    ∃ x, f x < c := by
  by_contra! hn
  have t := avg_mono P (f := fun _ => c) (g := f) (fun x _ => hn x)
  rw [avg_const] at t
  exact h.not_ge t

def iid (n : ℕ) (P : Law Ω) := productLaw (fun _ : Fin n => P)

lemma iid_prod (P : Law Ω) (f : Ω → ℝ) (n : ℕ) :
    avg (iid n P) (fun z => ∏ t, f (z t)) = (avg P f)^n := by
  simp only [iid,avg,productLaw,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun x => P.w x * f x)]
  simp

lemma iid_pos {P : Law Ω} {n : ℕ} {z : Fin n → Ω} (hz : 0 < (iid n P).w z) (i : Fin n) :
    0 < P.w (z i) := by
  by_contra! h
  have eq := le_antisymm h (P.nonneg _)
  exact hz.ne' (prod_eq_zero (mem_univ i) eq)

/-- All off-diagonal terms vanish by the actual product law. -/
theorem iid_variance (P : Law Ω) (f : Ω → ℝ) (hf : avg P f = 0) (n : ℕ) :
    avg (iid n P) (fun z => (∑ i, f (z i))^2) = (n:ℝ) * avg P (fun x => (f x)^2) := by
  have diag (i : Fin n) :
      avg (iid n P) (fun z => f (z i) * f (z i)) = avg P (fun x => (f x)^2) := by
    simp only [sq]
    exact productLaw_marginal (fun _ : Fin n => P) i (fun x => f x * f x)
  have off (i j : Fin n) (h : j ≠ i) :
      avg (iid n P) (fun z => f (z i) * f (z j)) = 0 := by
    have e := productLaw_split (fun _ : Fin n => P) i f (fun z => f (z j))
      (fun x y e => by rw [e j h])
    dsimp only at e
    rw [productLaw_marginal (fun _ : Fin n => P) i f] at e
    exact e.trans (mul_eq_zero_of_left hf _)
  have expand (z : Fin n → Ω) : (∑ i, f (z i))^2 =
      ∑ i, ∑ j, f (z i)*f (z j) := by rw [sq,sum_mul]; simp only [mul_sum]
  simp only [expand]
  rw [avg_sum]
  calc
    _ = ∑ _ : Fin n, avg P (fun x => (f x)^2) := by
      apply sum_congr rfl
      intro i _
      rw [avg_sum,sum_eq_single i]
      · exact diag i
      · exact fun j _ hj => off i j hj
      · simp
    _ = _ := by simp

/-- Combine one independent book column per time with its conditional
finite output. Finiteness justifies exchanging the order of all sums. -/
theorem iid_pairs (P : Law A) (V : A → Law B) (Q : Law (A × B))
    (he : ∀ z, Q.w z = P.w z.1 * (V z.1).w z.2)
    (n : ℕ) (f : (Fin n → A) → (Fin n → B) → ℝ) :
    avg (iid n Q) (fun z => f (fun i => (z i).1) (fun i => (z i).2)) =
    avg (iid n P) (fun x => avg (productLaw (fun i => V (x i))) (f x)) := by
  let e : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
    ⟨fun z i => (z.1 i,z.2 i),fun z => (fun i => (z i).1,fun i => (z i).2),
      fun _ => rfl,fun _ => rfl⟩
  unfold avg
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [iid,productLaw,he,e,Equiv.coe_fn_mk,prod_mul_distrib,mul_assoc]

end Channel.Coding

#print axioms Channel.Coding.iid_variance
#print axioms Channel.Coding.iid_pairs
