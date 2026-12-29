module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Path.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A neutral magnetic word admits insertion and deletion by true
lattice edges. The induction is stable under both operations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal Thermal.Heat Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open Real MeasureTheory XY
open NonGaussian.Bridge.Arm (readCharge readCharge_one readCharge_inv abs_readCharge_le)
open scoped InnerProductSpace

variable {ν : Bond.State} {θ ψ : Charge Site} {d δ C : ℝ}


theorem charge_walk (P : Charge Site → Prop)
    (ht : ∀ r, P r → ∀ e : LatticeBond,
      P (r * sourcePair e.1 (target e)) ∧ P (r / sourcePair e.1 (target e)))
    (ψ : Charge Site) (hp : P ψ) (p q : Site) :
    P (ψ * sourcePair p q) := by
  let A (z : Site) := P (ψ * sourcePair p z)
  have forward (e : LatticeBond) (he : A e.1) : A (target e) := by
    unfold A at he ⊢
    rw [show sourcePair p (target e) = sourcePair p e.1 * sourcePair e.1 (target e)
      from (div_mul_div_cancel ..).symm,← mul_assoc]
    exact (ht _ he e).1
  have backward (e : LatticeBond) (he : A (target e)) : A e.1 := by
    unfold A at he ⊢
    rw [show sourcePair p e.1 = sourcePair p (target e) / sourcePair e.1 (target e)
      from (div_div_div_cancel_right ..).symm,← mul_div_assoc]
    exact (ht _ he e).2
  have origin : A p := by simpa [A,sourcePair] using hp
  have move (r : Site) (hr : A r) (i : Fin 3) (m : ℤ) :
      A (r + m • Pi.single i (1:ℤ)) := by
    induction m using Int.induction_on with
    | zero => simpa using hr
    | succ m ih =>
      rw [add_smul,one_smul,← add_assoc]
      exact forward (_,i) ih
    | pred m ih =>
      rw [sub_smul,one_smul,← add_sub_assoc]
      refine backward (_,i) ?_
      rw [target,sub_add_cancel]
      exact ih
  have carrier (A' : Finset (Fin 3)) :
      A (p + ∑ i ∈ A', (q i - p i) • Pi.single i (1:ℤ)) := by
    induction A' using Finset.induction_on with
    | empty => simpa using origin
    | @insert i A' hi ih =>
      rw [Finset.sum_insert hi,add_comm ((q i - p i) • _),← add_assoc]
      exact move _ ih _ _
  have he : (∑ i, (q i - p i) • Pi.single i (1:ℤ)) = q-p := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hu := carrier Finset.univ
  rw [he,add_comm p,sub_add_cancel] at hu
  exact hu

theorem charge_closure (P : Charge Site → Prop) (h₁ : P 1)
    (ht : ∀ r, P r → ∀ e : LatticeBond,
      P (r * sourcePair e.1 (target e)) ∧ P (r / sourcePair e.1 (target e)))
    (hθ : θ ∈ Subgroup.closure (Set.range (Function.uncurry sourcePair))) : P θ := by
  suffices hh : ∀ ψ, P ψ → P (ψ*θ) ∧ P (ψ/θ) by simpa only [one_mul] using (hh 1 h₁).1
  induction hθ using Subgroup.closure_induction with
  | mem r hr =>
    obtain ⟨⟨x,y⟩,rfl⟩ := hr
    intro ψ hp
    change P (ψ * sourcePair x y) ∧ P (ψ / sourcePair x y)
    rw [div_eq_mul_inv,show (sourcePair x y)⁻¹ = sourcePair y x from inv_div ..]
    exact ⟨charge_walk P ht ψ hp x y,charge_walk P ht ψ hp y x⟩
  | one => exact fun ψ hp => by simpa using hp
  | mul x y _ _ hx hy =>
    intro ψ hp
    rw [← mul_assoc,show ψ / (x*y) = ψ/x/y by
      simp only [div_eq_mul_inv,mul_inv_rev,mul_comm y⁻¹, mul_assoc]]
    exact ⟨(hy _ (hx ψ hp).1).1,(hy _ (hx ψ hp).2).2⟩
  | inv x _ hx =>
    intro ψ hp
    rw [← div_eq_mul_inv,div_inv_eq_mul]
    exact (hx ψ hp).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
end
