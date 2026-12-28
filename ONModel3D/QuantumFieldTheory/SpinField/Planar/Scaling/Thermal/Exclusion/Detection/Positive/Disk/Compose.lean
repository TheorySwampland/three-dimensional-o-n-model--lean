module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Bare

/-! Each unnormalized insertion is exactly the Gibbs projection
followed by the corresponding ordinary angular gate. The adjoint
reverses their order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask Core Rim Base Outer rim separate trial readings radial density)
open Cross.Plane (State value agrees)

variable {S : Mask h} {J : Type} (b : Bin S J) (j : J)

open Split (actual actual_ae)
open ContinuousLinearMap (adjoint adjoint_inner_left)
open InnerProductSpace (rankOne rankOne_apply)

variable (hh : 1 ≤ h)

theorem project_inner (u : Split.Column S) (x y : State) :
    ⟪actual hh u.project x,y⟫_ℝ = ⟪x,actual hh u.project y⟫_ℝ := by
  rw [← (rim S hh).inner_map_map,← (rim S hh).inner_map_map x,L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [actual_ae hh u.project x,actual_ae hh u.project y] with p ha hb
  rw [ha,hb]
  change ⟪⟪u.wave p.2,rim S hh x p⟫_ℝ • u.wave p.2,rim S hh y p⟫_ℝ =
    ⟪rim S hh x p,⟪u.wave p.2,rim S hh y p⟫_ℝ • u.wave p.2⟫_ℝ
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (rim S hh x p),mul_comm]

variable [Fintype J]

theorem compose (x : State) :
    b.raw hh j x = b.gate j (actual hh (column S).project x) := by
  refine ext_inner_right ℝ fun y => (Split.dense_trials h).induction_on
    (p := fun y => ⟪b.raw hh j x,y⟫_ℝ = ⟪b.gate j (actual hh (column S).project x),y⟫_ℝ)
    y (isClosed_eq (by fun_prop) (by fun_prop)) fun G => ?_
  rw [gate_inner,← (rim S hh).inner_map_map,
    ← (rim S hh).inner_map_map (actual hh (column S).project x),L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [b.raw_ae hh j x,actual_ae hh (column S).project x,b.fiber_gate j hh G]
    with p ha hb hc
  rw [ha,hb]
  change _ = ⟪⟪(column S).wave p.2,rim S hh x p⟫_ℝ • (column S).wave p.2,
    rim S hh (b.gate j (trial h G.val)) p⟫_ℝ
  rw [real_inner_smul_left,real_inner_smul_left]
  refine congrArg (_ * ·) ?_
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  have he : ⇑(b.piece p.2 j) =ᵐ[prior (Core S)] (b.region p.2 j).indicator
      ((column S).wave p.2) := MemLp.coeFn_toLp _
  filter_upwards [he,hc] with a hv hw
  rw [hv,hw]
  by_cases hm : a ∈ b.region p.2 j <;> simp [hm]

theorem compose_back (x : State) :
    adjoint (b.raw hh j) x = actual hh (column S).project (b.gate j x) := by
  refine ext_inner_right ℝ fun y => ?_
  rw [adjoint_inner_left,compose,← gate_inner,project_inner]

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
