module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump

/-! Shrinking tests preserve the local translation velocity around
each insertion and recover the pointwise work. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion

open Critical Filter Metric QFTInfra.Foundation
open Collision.Split (bump bump_at)
open FirstZero.Ball (Separate eventually_separate integrate integrate_limit_open)
open scoped Topology

variable {n : ℕ} {v : Velocity} {F : Entries} {y u : Config 2 n}

theorem eventually_bumps (hy : y ∈ zone v u) :
    ∀ᶠ j in atTop, Separate (fun k => bump (y k) j) ∧
      (∀ k, HasCompactSupport ⇑(bump (y k) j)) ∧
      ∀ k i, ∀ x ∈ tsupport ⇑(bump (y k) j), v i =ᶠ[𝓝 x] fun _ => u k i := by
  have hflat (k : Fin n) (i : Fin 3) :
      ∀ᶠ j in atTop, ∀ x ∈ tsupport ⇑(bump (y k) j), v i =ᶠ[𝓝 x] fun _ => u k i := by
    obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp (hy.2 k i).eventually_nhds
    filter_upwards [Rotation.radius_tendsto.eventually_le_const hr] with j hj x hx
    exact hball (closure_minimal ((bump_at (y k) j).mono hj).support isClosed_closedBall hx)
  have hsep := eventually_separate (F := fun j k => bump (y k) j) hy.1
    Rotation.radius_tendsto (fun j k => bump_at (y k) j)
  filter_upwards [hsep, eventually_all.mpr fun k => eventually_all.mpr (hflat k)] with j hj hf
  exact ⟨hj,fun k => (bump_at (y k) j).hasCompactSupport,hf⟩

theorem force_bump_limit (h : Regular F) (l : Fin n → Fin 2) (hv : Solenoidal v)
    (hy : y ∈ zone v u) :
    Tendsto (fun j => integrate (force F l v) (fun k => bump (y k) j)) atTop
      (𝓝 (force F l v y)) :=
  integrate_limit_open (open_zone v u) (continuous_force h l hv) hy
    Rotation.radius_tendsto (fun j k => bump_at (y k) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion
end
