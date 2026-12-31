module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A word of angular insertions differs from its last factor
alone by at most the product of the individual costs minus one.
Only the operator norms at time zero enter the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Filter Set Real Perturb
open UniqueCFT.Modular
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {α β δ a b : ℝ} {n i : ℕ}

local notation "S₀" => standard h h'
local notation "J₀" => modularConjugation S₀
local notation "U₀" => (fun t => LinearIsometryEquiv.toLinearIsometry (unitary S₀ t))

variable {ι : Type} {V : ι → ℂ → H →L[ℂ] H} {A : ℂ → H →L[ℂ] H}
    {c : ι → ℝ} {l : List (ℝ × ι)}

def extend {E : Type} (A : E) (V : ι → E) : Option ι → E
  | none => A
  | some i => V i

theorem extend_orbit (hA : Orbit h h' A) (hV : ∀ i, Orbit h h' (V i)) :
    ∀ i, Orbit h h' (extend A V i)
  | none => hA
  | some i => hV i

omit [CompleteSpace H] in
theorem extend_bound (ha : ‖A 0‖ ≤ a) (hb : ∀ i, ‖V i 0‖ ≤ c i) :
    ∀ i, ‖extend A V i 0‖ ≤ extend a c i
  | none => ha
  | some i => hb i

theorem tag_cost (a : ℝ) (c : ι → ℝ) (l : List (ℝ × ι)) :
    cost (extend a c) (tag l) = cost c l := by
  simp only [cost,tag,List.map_map]
  rfl

omit [CompleteSpace H] in
theorem tag_product (A : ℂ → H →L[ℂ] H) (V : ι → ℂ → H →L[ℂ] H)
    (l : List (ℝ × ι)) (z : ℂ) :
    orbitProduct (extend A V) (tag l) z = orbitProduct V l z := by
  simp only [orbitProduct,tag,List.map_map]
  rfl

theorem front_bound (hΩ : ‖Ω‖ ≤ 1) (hA : Orbit h h' A) (ha : ‖A 0‖ ≤ a)
    (hV : ∀ i, Orbit h h' (V i)) (hb : ∀ i, ‖V i 0‖ ≤ c i)
    (ht : α ∈ Icc 0 π) (ho : Ordered l) (hle : ∀ q ∈ l, α ≤ q.1) :
    ‖A (α * Complex.I) (orbitWord V Ω l)‖ ≤ a * cost c l := by
  have he : Ordered ((α,none) :: tag l) := by
    have hr := tag_ordered ho
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,hr.2⟩⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ht
      exact hr.1 _ hp
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hle _ hq
  have hu := (orbitWords (extend_orbit hA hV) (extend_bound ha hb)).norm_le hΩ _ _ rfl he
  change ‖A (0 + α * Complex.I) (orbitProduct (extend A V) (tag l) 0 Ω)‖ ≤
    a * cost (extend a c) (tag l) at hu
  rw [zero_add,tag_product,tag_cost] at hu
  exact hu

def linked (l : List (ℝ × ι)) (α : ℝ) := tag l ++ [(α,none)]

theorem linked_cost (a b : ℝ) (l : List (ℝ × ι)) (α : ℝ) :
    cost (extend a (fun _ => b)) (linked l α) = b^l.length * a := by
  induction l with
  | nil => simp [linked,tag,cost,extend]
  | cons q l ih =>
    change b * cost (extend a (fun _ => b)) (linked l α) = _
    rw [ih,List.length_cons,pow_succ',mul_assoc]

theorem linked_error (hΩ : ‖Ω‖ ≤ 1) (hA : Orbit h h' A) (ha : ‖A 0‖ ≤ a)
    (hV : ∀ i, Orbit h h' (V i)) (hb : ∀ i, ‖V i 0‖ ≤ b)
    (hd : ∀ i, ‖V i 0 - 1‖ ≤ b-1) (ho : Ordered (linked l α)) :
    ‖orbitWord (extend A V) Ω (linked l α) - A (α * Complex.I) Ω‖ ≤
      a * (b ^ l.length - 1) := by
  induction l with
  | nil => simp [orbitWord,orbitProduct,linked,tag,extend]
  | cons p l ih =>
    let X := fun z => V p.2 z - 1
    have hx : Orbit h h' X := by
      simpa only [X,neg_smul,one_smul,sub_eq_add_neg] using
        (hV p.2).add (Orbit.const (-1))
    have h₀ : Ordered (linked l α) :=
      ⟨fun q hq => ho.1 _ (List.mem_cons_of_mem _ hq),(List.pairwise_cons.mp ho.2).2⟩
    have hu := front_bound hΩ hx (hd p.2) (extend_orbit hA hV)
      (extend_bound ha hb) (ho.1 _ List.mem_cons_self) h₀ (List.pairwise_cons.mp ho.2).1
    rw [linked_cost] at hu
    let y := orbitWord (extend A V) Ω (linked l α)
    have he : orbitWord (extend A V) Ω (linked (p::l) α) = V p.2 (p.1 * Complex.I) y := by
      simp only [y,orbitWord,orbitProduct,linked,tag,List.map_cons,List.cons_append,
        List.prod_cons,mul_apply_eq_comp,zero_add,extend]
    rw [he,List.length_cons,pow_succ]
    change ‖V p.2 (p.1 * Complex.I) y - _‖ ≤ _
    have h₁ : ‖V p.2 (p.1 * Complex.I) y - y‖ ≤ (b-1)*(b^l.length*a) := hu
    exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
      ((add_le_add h₁ (ih h₀)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
