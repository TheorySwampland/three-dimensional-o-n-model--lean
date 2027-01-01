module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Ledger
import Mathlib.Tactic.Ring

/-! After charging the support size of a parent label, sum its
alternatives against one child component budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion


open Reference Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {I X E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Gas I} {S : Finset I} {rank : I → ℕ}
    {U : I → Finset X} {N : X → Finset X} {d : I → ℕ} {B : ℝ}
    {a : E → I → ℂ} {z : E}

variable {J A F : Type} [CommSemiring A] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)]
    {H : Gas X} {T : Finset (Finset X)}
    {Y : Finset X → A →+ F} {K : ∀ j, P j → A}

namespace Registration

variable {l : J → ℕ} {d : I → ℕ} {U : I → Finset X} {N : X → Finset X}
    (r : Registration (blocks G) (pieces G S) H T J)

variable {w : I → ℝ} {cost : J → ℝ} {α : ℝ} {p : ∀ j, P j}

def scaled (p : ∀ j, P j) (α : ℝ) (l : J → ℕ) (j : J) :=
  ‖p j‖ * exp (α * l j)

theorem allocation (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ j ∈ r.domain, ‖p j‖ ≤ cost j * ∏ i ∈ r.label j, w i)
    (hc : ∀ t ∈ pieces G S, ∑ j ∈ fiber r.domain r.label t,
      cost j * exp ((α+2)*(l j:ℝ)) ≤ exp ((∑ i ∈ t, d i : ℕ):ℝ))
    (t : Finset I) (ht : t ∈ pieces G S) :
    ∑ j ∈ fiber r.domain r.label t, scaled p α l j * exp (2*(l j:ℝ)) ≤
      componentCost w d t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc t ht) (prod_nonneg fun i _ => hw i))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj := fiber_entry hj
  have he := hp j hj.1
  rw [hj.2] at he
  rw [scaled,mul_assoc,← Real.exp_add,add_mul]
  exact (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq (by ring)

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
