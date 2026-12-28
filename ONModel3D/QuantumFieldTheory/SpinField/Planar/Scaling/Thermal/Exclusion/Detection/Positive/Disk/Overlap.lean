module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Tests

/-! For both the angular and the Gibbs projections a single
vacuum overlap is already the squared norm. -/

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

namespace Cone

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)

variable {ι : Type*} {u : Ultrafilter ι} {P : Fiber} {F : Frame P (u : Filter ι)}
  {v w : ι → State} {x y z : P.E}


open Split (Carries)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)

variable {R : (ι → State) → P.E → Prop}
  {Y : ι → State →L[ℝ] State} {A : P.E →L[ℝ] P.E}

variable [CompleteSpace P.E] {o : P.E}

theorem Tests.read_projection (ht : Tests F R) (ho : R (fun _ => origin) o)
    (hr : Reads R u v x)
    (hv : ∀ i, ⟪v i,origin⟫_ℝ = ‖v i‖^2) (hx : ⟪x,o⟫_ℝ = ‖x‖^2) :
    Realizes F v x := by
  refine ht.saturate hr ?_
  have he := (hr _ _ ho).sqrt
  simp only [hv,hx,Real.sqrt_sq (norm_nonneg _)] at he
  exact he

end Cone

namespace Gibbs

open Split (Mask actual rim)
open Cross.Plane (State)

theorem project_twice (S : Mask h) (hh : 1 ≤ h) (x : State) :
    actual hh (column S).project (actual hh (column S).project x) =
      actual hh (column S).project x := by
  let U := (column S).project
  apply (rim S hh).injective
  apply Lp.ext
  filter_upwards [Split.actual_ae hh U (actual hh U x),Split.actual_ae hh U x] with p ha hb
  change rim S hh (actual hh U (actual hh U x)) p = rim S hh (actual hh U x) p
  rw [ha,hb]
  let w := (column S).wave p.2
  let y := rim S hh x p
  change ⟪w,⟪w,y⟫_ℝ • w⟫_ℝ • w = ⟪w,y⟫_ℝ • w
  have hw : ‖w‖ = 1 := (column S).unit p.2
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hw,one_pow,mul_one]

theorem overlap (S : Mask h) (hh : 1 ≤ h) :
    ⟪(column S).reference hh,origin⟫_ℝ = ‖(column S).reference hh‖^2 := by
  rw [← real_inner_self_eq_norm_sq,Split.Column.reference,
    ← Bin.project_inner,project_twice]

namespace Bin

variable {S : Mask h} {J : Type} (b : Bin S J) (j : J)

theorem gate_twice (x : State) : b.gate j (b.gate j x) = b.gate j x := by
  apply Cross.Plane.embed.injective
  apply Lp.ext
  filter_upwards [Cross.Plane.agrees (b.gate j (b.gate j x)),Cross.Plane.agrees (b.gate j x),
    b.gate_ae j (b.gate j x),b.gate_ae j x] with σ ha hb hc hd
  rw [ha,hb,hc]
  by_cases hm : σ ∈ b.event j
  · exact Set.indicator_of_mem hm _
  rw [Set.indicator_of_notMem hm,hd,Set.indicator_of_notMem hm]

theorem overlap :
    ⟪b.gate j origin,origin⟫_ℝ = ‖b.gate j origin‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← gate_inner,gate_twice]

end Bin
end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
