import Channel
import Progression
import Pairing

/-! Construct a table with a small boundary for any finite real family.
The interior coordinates are functionals on the outer layer. -/
noncomputable section
namespace Channel
open Module Finset
open scoped Classical

variable {W U V : Space} {I H G R J : Type}

private theorem dual_extension [FiniteDimensional ℚ V]
    {p : H → Dual ℚ V} (hp : LinearIndependent ℚ p) :
    ∃ (G : Type) (_ : Fintype G) (b : Basis (H ⊕ G) ℚ V),
      ∀ h x, b.repr x (.inl h) = p h x := by
  let d := Basis.sumExtend hp
  have : Finite (H ⊕ ↥(Basis.sumExtendIndex hp)) := Module.Finite.finite_basis d
  have : Finite ↥(Basis.sumExtendIndex hp) := Finite.of_injective
    (Sum.inr (α := H)) Sum.inr_injective
  let e := Module.evalEquiv ℚ V
  refine ⟨_, Fintype.ofFinite _, d.dualBasis.map e.symm, fun h x => ?_⟩
  rw [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Basis.dualBasis_repr]
  change d (.inl h) x = p h x
  have hd : d (.inl h) = p h := by
    rw [show d = Basis.sumExtend hp from rfl, Basis.sumExtend, Basis.reindex_apply]
    rw [Basis.extend_apply_self]
    rfl
  rw [hd]

private theorem coordinates [FiniteDimensional ℚ V]
    (hw : W ≤ U) (hu : U ≤ V) (b : Basis H ℚ W)
    {l : Functional} (hl : Perfect U l) :
    ∃ (G : Type) (_ : Fintype G) (c : Basis (H ⊕ G) ℚ V),
      ∀ h x, c.repr x (.inl h) = l ((b h : ℝ) * x) := by
  have hinj : LinearMap.ker (paired W V l) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun x hx => Subtype.ext ?_
    exact hl x (hw x.property) fun y hy => LinearMap.congr_fun hx ⟨y, hu hy⟩
  exact dual_extension (b.linearIndependent.map' _ hinj)

private theorem probes [Fintype I] [FiniteDimensional ℚ U]
    (b : Basis I ℚ U) {l : Functional} (hl : Perfect U l) :
    ∃ u : I → ℝ, ∀ z ∈ U, ∑ i, (l (z * b i) : ℝ) * u i = z := by
  let e := LinearEquiv.ofBijective (paired U U l) hl.bijective
  let f := U.subtype.comp e.symm.toLinearMap
  refine ⟨fun i => f (b.coord i), fun z hz => ?_⟩
  have he := congrArg f (b.sum_dual_apply_smul_coord (e ⟨z,hz⟩))
  rw [show f (e ⟨z,hz⟩) = z by
    change (e.symm (e ⟨z,hz⟩) : ℝ) = _
    rw [e.symm_apply_apply]] at he
  simp only [map_sum, map_smul, Rat.smul_def] at he
  exact he

private theorem integral_coords [Fintype I] {y : I → ℝ} (hy : LinearIndependent ℚ y) :
    Function.Injective (fun z : I → ℤ => dot y (fun i => (z i : ℝ))) := by
  intro x z h
  have he : ∑ i, (x i : ℚ) • y i = ∑ i, (z i : ℚ) • y i := by
    simpa [dot, Rat.smul_def, mul_comm] using h
  funext i
  exact_mod_cast Fintype.linearIndependent_iffₛ.mp hy _ _ he i

private theorem basis_expansion [Fintype I] (b : Basis I ℚ V) (x : V)
    (q : ℕ) (z : I → ℤ) (hz : ∀ i, (z i : ℚ) = q * b.repr x i) :
    (q : ℝ) * x = ∑ i, (b i : ℝ) * (z i : ℝ) := by
  have he := congrArg V.subtype (b.sum_repr x)
  simp only [map_sum, map_smul, Rat.smul_def, Submodule.subtype_apply] at he
  rw [← he, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi := congrArg (fun r : ℚ => (r : ℝ)) (hz i)
  push_cast at hi
  rw [hi]
  ring

variable [Fintype I] [Fintype H] [Fintype G] [Fintype R] [Fintype J]

private theorem construct (a : R → J → ℝ) (b : Basis H ℚ W) (d : Basis I ℚ U)
    (c : Basis (H ⊕ G) ℚ V) (l : Functional)
    (hc : ∀ h x, c.repr x (.inl h) = l ((b h : ℝ) * x))
    (u : I → ℝ) (hu : ∀ z ∈ U, ∑ i, (l (z * d i) : ℝ) * u i = z)
    (h₁ : ∀ r j x, x ∈ W → a r j * x ∈ U)
    (h₂ : ∀ r j x, x ∈ U → a r j * x ∈ V) :
    ∃ t : Table a I H G, LinearIndependent ℚ t.v := by
  let x : R → J → I → V := fun r j i => ⟨_, h₂ r j _ (d i).property⟩
  let m := fun p : R × (H ⊕ G) × J × I => c.repr (x p.1 p.2.2.1 p.2.2.2) p.2.1
  obtain ⟨q,hq,z,hz⟩ := denominators m
  let A := fun r k j i => z (r,k,j,i)
  let v := fun h => (q : ℝ) * (b h : ℝ)
  obtain ⟨S,hs⟩ := uniform_nat (fun h => |v h|)
  obtain ⟨B,hB⟩ := uniform_nat (fun p : R × (H ⊕ G) =>
    ((∑ j, ∑ i, |A p.1 p.2 j i| : ℤ) : ℝ))
  have hq' : (q : ℝ) ≠ 0 := by positivity
  refine ⟨{ q := q, qne := hq', u := u, y := fun i => d i, v := v,
            basis := fun k => c k, A := A, B := B, V := S, speed := hs,
            unique := integral_coords (c.linearIndependent.map' V.subtype V.ker_subtype),
            synth := ?_, probe := ?_, bound := ?_ }, ?_⟩
  · intro r j i
    rw [mul_assoc]
    exact basis_expansion c (x r j i) q _ (fun k => hz (r,k,j,i))
  · intro r h j
    change _ = (q : ℝ) * (b h : ℝ) * a r j
    rw [mul_assoc, mul_comm (b h : ℝ), ← hu _ (h₁ r j _ (b h).property), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi : (A r (.inl h) j i : ℚ) = q * c.repr (x r j i) (.inl h) := hz _
    rw [hc] at hi
    have he := congrArg (fun r : ℚ => (r : ℝ)) hi
    push_cast at he
    rw [he, mul_assoc]
    change (q : ℝ) * ((l ((b h : ℝ) * (a r j * (d i : ℝ))) : ℝ) * u i) = _
    rw [← mul_assoc (b h : ℝ), mul_comm (b h : ℝ)]
  · intro r k
    have he := hB (r,k)
    dsimp only at he
    exact_mod_cast he
  · let f := (LinearMap.mul ℚ ℝ (q : ℝ)).comp W.subtype
    exact b.linearIndependent.map' f (LinearMap.ker_eq_bot'.mpr fun w hw =>
      Subtype.ext ((mul_eq_zero.mp (show (q : ℝ) * (w : ℝ) = 0 from hw)).resolve_left hq'))

/-- The basis sizes and all constants are fixed before the modulus or precision. -/
theorem real_table (a : R → J → ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ (I H G : Type) (_ : Fintype I) (_ : Fintype H) (_ : Fintype G)
      (t : Table a I H G), LinearIndependent ℚ t.v ∧
        0 < Fintype.card H ∧ (Fintype.card G : ℝ) ≤ δ * Fintype.card H := by
  let f := fun p : R × J => a p.1 p.2
  obtain ⟨n,hn⟩ := slow_growth f hd
  let b := finBasis ℚ (layer f n)
  let d := finBasis ℚ (layer f (n+1))
  obtain ⟨l,hl⟩ := perfect_exists (layer f (n+1))
  obtain ⟨G,fg,c,hc⟩ := coordinates (layer_le f n) (layer_le f (n+1)) b hl
  obtain ⟨u,hu⟩ := probes d hl
  obtain ⟨t,ht⟩ := construct a b d c l hc u hu
    (fun r j => layer_mul f n (r,j)) (fun r j => layer_mul f (n+1) (r,j))
  refine ⟨_,_,G,_,_,fg,t,ht,?_,?_⟩
  · rw [Fintype.card_fin]; exact layer_pos f n
  · rw [finrank_eq_card_basis c, Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at hn
    rw [Fintype.card_fin]
    linarith

end Channel

#print axioms Channel.real_table
