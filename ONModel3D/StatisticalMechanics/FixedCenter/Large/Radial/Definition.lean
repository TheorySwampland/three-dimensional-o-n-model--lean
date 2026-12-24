module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Stokes
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Aligned
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Definition

/-! Unit spins joined to further unit spins whose couplings are proportional to
free lengths, uniform-phase-diagram/arm/radial.md, lines 16–31. Every new site is
coupled to two old sites and to the field. The direction of a new site and its
length together give a Gaussian vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection

/-- A graph with a field, and new sites joined to two old sites each. -/
structure Frame (I E P : Type) where
  source : E → I
  target : E → I
  coupling : E → ℝ
  field : I → ℝ
  left : P → I
  right : P → I
  strength : P → ℝ
  pull : ℝ

namespace Frame

variable {I E P : Type} (M : Frame I E P)

/-- The first ends of all edges. -/
def tail : E ⊕ (P ⊕ P) → I ⊕ P := Sum.elim (Sum.inl ∘ M.source) (Sum.elim Sum.inr Sum.inr)

/-- The second ends of all edges. -/
def head : E ⊕ (P ⊕ P) → I ⊕ P :=
  Sum.elim (Sum.inl ∘ M.target) (Sum.elim (Sum.inl ∘ M.left) (Sum.inl ∘ M.right))

/-- The couplings for given lengths. -/
def bond (t : P → ℝ) : E ⊕ (P ⊕ P) → ℝ :=
  Sum.elim M.coupling (Sum.elim (fun p => t p * M.strength p) fun p => t p * M.strength p)

/-- The fields for given lengths. -/
def tilt (t : P → ℝ) : I ⊕ P → ℝ := Sum.elim M.field fun p => t p * M.pull

/-- All couplings and fields are nonnegative. -/
structure Ferromagnetic : Prop where
  coupling : ∀ e, 0 ≤ M.coupling e
  field : ∀ i, 0 ≤ M.field i
  strength : ∀ p, 0 ≤ M.strength p
  pull : 0 ≤ M.pull

variable {M} in
theorem Ferromagnetic.bond (h : M.Ferromagnetic) {t : P → ℝ} (ht : ∀ p, 0 ≤ t p)
    (e : E ⊕ (P ⊕ P)) : 0 ≤ M.bond t e := by
  rcases e with e | p | p
  · exact h.coupling e
  · exact mul_nonneg (ht p) (h.strength p)
  · exact mul_nonneg (ht p) (h.strength p)

variable {M} in
theorem Ferromagnetic.tilt (h : M.Ferromagnetic) {t : P → ℝ} (ht : ∀ p, 0 ≤ t p) (i : I ⊕ P) :
    0 ≤ M.tilt t i := by
  rcases i with i | p
  · exact h.field i
  · exact mul_nonneg (ht p) h.pull

variable [Fintype I] [Fintype E] [Fintype P] {N : ℕ+}

/-- The action for given lengths as a polynomial of all spins. -/
def action (a : Fin N) (t : P → ℝ) : Poly (I ⊕ P) N := act a M.tail M.head (M.bond t) (M.tilt t) 0

/-- The sum of the two neighbours and the field at a new site. -/
def force (a : Fin N) (p : P) (k : Fin N) : Poly (I ⊕ P) N :=
  C (M.strength p) * (X (Sum.inl (M.left p), k) + X (Sum.inl (M.right p), k)) +
    if k = a then C M.pull else 0

/-- The coupling of a new spin of unit length to its neighbours and to the field. -/
def lean (a : Fin N) (p : P) : Poly (I ⊕ P) N := link (Sum.inr p) (M.force a p)

omit [Fintype I] [Fintype E] [Fintype P] in
theorem lean_eq (a : Fin N) (p : P) : M.lean a p =
    C (M.strength p) * (∑ k, X (Sum.inr p, k) * X (Sum.inl (M.left p), k) +
      ∑ k, X (Sum.inr p, k) * X (Sum.inl (M.right p), k)) + C M.pull * X (Sum.inr p, a) := by
  simp only [lean, link, force, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  · congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  · ring

theorem action_eq (a : Fin N) (t : P → ℝ) :
    M.action a t = M.action a 0 + ∑ p, C (t p) * M.lean a p := by
  simp only [action, act, tail, head, bond, tilt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, Pi.zero_apply, zero_mul, map_zero, Finset.sum_const_zero, add_zero,
    lean_eq, mul_add, Finset.sum_add_distrib, C_mul, mul_assoc]
  ring

variable [DecidableEq P]

/-- One length enters linearly. -/
theorem action_update (a : Fin N) (t : P → ℝ) (p : P) (r : ℝ) :
    M.action a (Function.update t p r) =
      M.action a (Function.update t p 0) + C r * M.lean a p := by
  rw [action_eq, M.action_eq a (Function.update t p 0), add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ (fun q => C (Function.update t p 0 q) * M.lean a q) (Finset.mem_univ p)]
  have h (r : ℝ) : ∑ q ∈ Finset.univ.erase p, C (Function.update t p r q) * M.lean a q =
      ∑ q ∈ Finset.univ.erase p, C (t q) * M.lean a q :=
    Finset.sum_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [h, h, Function.update_self, Function.update_self, map_zero, zero_mul, zero_add, add_comm]

variable [DecidableEq I]

omit [Fintype I] [Fintype E] [Fintype P] in
theorem free_force (a : Fin N) (p q : P) (k : Fin N) : Free (Sum.inr q) (M.force a p k) := by
  refine Free.add (Free.mul (free_C _ _) (Free.add ?_ ?_)) ?_
  · exact free_X Sum.inl_ne_inr k
  · exact free_X Sum.inl_ne_inr k
  · split_ifs
    · exact free_C _ _
    · exact fun _ => map_zero _

theorem free_action (a : Fin N) (t : P → ℝ) (p : P) :
    Free (Sum.inr p) (M.action a (Function.update t p 0)) := by
  rw [action_eq]
  refine Free.add ?_ (Free.sum fun q _ => ?_)
  · have h0 (e : P) : Free (Sum.inr p) (C ((0 : P → ℝ) e * M.strength e) : Poly (I ⊕ P) N) :=
      free_C _ _
    simp only [action, act, tail, head, bond, tilt, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, Pi.zero_apply, zero_mul, map_zero, Finset.sum_const_zero,
      add_zero]
    refine Free.add (Free.sum fun e _ => Free.mul (free_C _ _) (Free.sum fun k _ => Free.mul ?_ ?_))
      (Free.sum fun i _ => Free.mul (free_C _ _) ?_)
    all_goals exact free_X Sum.inl_ne_inr _
  · by_cases hq : q = p
    · subst hq
      rw [Function.update_self, map_zero, zero_mul]
      exact fun _ => map_zero _
    · refine Free.mul (free_C _ _) (Free.sum fun k _ => Free.mul (free_X ?_ k) (M.free_force a q p k))
      exact fun h => hq (Sum.inr_injective h)

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
