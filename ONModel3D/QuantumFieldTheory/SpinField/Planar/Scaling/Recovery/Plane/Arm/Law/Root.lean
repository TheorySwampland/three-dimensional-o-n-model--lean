module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Marginal

/-! The conditional product vacuum in the original sample coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law

open Critical (Spacing)
open Filter
open Scaling.Equator.Loop.Time.Light
open scoped Topology Real

variable (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y)

def rootVector (p : Index) : Wave.Layer p :=
  WithLp.toLp 2 fun w => (√(reference a X Y p w) : ℂ)
include hd in
theorem rootVector_norm (p : Index) : ‖rootVector a X Y p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simpa only [rootVector, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (reference_nonneg a X Y p _)] using sum_reference a X Y p hd

def root : Ultra.sections Wave.Layer :=
  ⟨rootVector a X Y,1,fun p => (rootVector_norm a X Y hd p).le⟩

theorem root_apply (p : Index) (w : Words p) :
    (root a X Y hd).val p w = (√(reference a X Y p w) : ℂ) := rfl

theorem root_norm (p : Index) : ‖(root a X Y hd).val p‖ = 1 :=
  rootVector_norm a X Y hd p

theorem norm_root (V : Ultrafilter Index) : ‖Ultra.vector V (root a X Y hd)‖ = 1 :=
  tendsto_nhds_unique (Ultra.norm_vector V (root a X Y hd))
    (tendsto_const_nhds.congr fun p => (root_norm a X Y hd p).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law
end
