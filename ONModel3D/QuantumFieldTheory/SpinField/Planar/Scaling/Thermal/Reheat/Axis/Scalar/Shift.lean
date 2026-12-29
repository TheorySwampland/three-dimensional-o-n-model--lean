module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Riesz
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Positive-time translations preserve the closed span of all
magnetic point probes. The time semigroup is self-adjoint there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Critical.Rotation QFTInfra.Foundation Set
open scoped InnerProductSpace

def Probe.later (p : Probe) (s : ℝ) (hs : 0 ≤ s) : Probe :=
  ⟨p.n,p.label,fun i => p.position i + s • Rotation.axis 0,
    p.positive.shift (by simpa [Rotation.axis] using hs)⟩

namespace Reflection

variable {Q : FieldLaw 2} (B : Reflection Q)

def span : Submodule ℂ B.Space := (Submodule.span ℂ (range B.vector)).topologicalClosure

def time (s : ℝ) := orbit (B.mirrors.axis 0) s 0

theorem symmetric {s : ℝ} (hs : 0 ≤ s) (x y : B.Space) :
    ⟪B.time s x,y⟫_ℂ = ⟪x,B.time s y⟫_ℂ := by
  let H := B.mirrors.axis 0
  have he : B.time s = H.time (normal (axis_forward 0)) s hs := by
    unfold time orbit
    apply congrArg H.translate
    apply Subtype.ext
    rw [orbitOffset_val 0 hs,map_zero,add_zero]
    rfl
  rw [he]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (H.time_selfAdjoint _ _ hs)) x y

theorem shift (p : Probe) {s : ℝ} (hs : 0 ≤ s) :
    B.time s (B.vector p) = B.vector (p.later s hs) := by
  rw [time,vector,map_smul]
  erw [B.charted.point_translate _ p.label p.positive _ hs,map_zero,add_zero]
  rfl

theorem closed : IsClosed (B.span : Set B.Space) := isClosed_closure

theorem member (p : Probe) : B.vector p ∈ B.span :=
  subset_closure (Submodule.subset_span ⟨p,rfl⟩)

theorem shift_mem {s : ℝ} (hs : 0 ≤ s) {x : B.Space} (hx : x ∈ B.span) :
    B.time s x ∈ B.span := by
  have h : B.span ≤ B.span.comap (B.time s).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (B.closed.preimage (B.time s).continuous)
    rintro _ ⟨p,rfl⟩
    change B.time s (B.vector p) ∈ B.span
    rw [B.shift p hs]
    exact B.member _
  exact h hx

theorem continuous_time (x : B.Space) : Continuous (fun s => B.time s x) :=
  ((B.mirrors.axis 0).continuous_translate x).comp
    ((continuous_orbitOffset 0).comp (continuous_id.prodMk continuous_const))

end Reflection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
