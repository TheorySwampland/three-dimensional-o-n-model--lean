module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Allowed.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Linear.Pull
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Grid

/-! On the meshes aligned with the dyadic wall, reflection in the
middle transports the exterior bound with the same constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter
open Cloud (Stage cluster cluster_le mesh_limit)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem allowed_flip (h : Regular ν z Δ) {c : ℝ} (hc : Dyadic c) (K : ℝ) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ f : Form,
      Allowed ν z true c K a f → Bounded ν z c K a (pull a.2 f) := by
  filter_upwards [(mesh_limit.mono_left cluster_le).eventually (height_flip hc)] with a ha f hf V hV
  have hv := hf (reflect a.2 V)
  rw [ha, inner_reflect h.free] at hv
  rw [pull_apply]
  exact hv (held_reflect a.2 hV)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
