module

public import UniqueCFT.Conformal.Cap.Rotate
public import UniqueCFT.Geometry.Wedge.Boost
public import UniqueCFT.Geometry.Wedge.Plane
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-! The physical frame of a rotated wedge whose first null origin has moved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn

open UniqueCFT.Cap UniqueCFT.Geometry.Wedge Set

/-- Change the first null origin, then rotate the spatial direction. -/
def frame (t θ : ℝ) : Point ≃ₜ Point :=
  (Homeomorph.subRight ((t,0,0) : Point)).trans (rotate θ)

theorem frame_apply (t θ : ℝ) (p : Point) :
    frame t θ p = rotate θ (p - (t,0,0)) := by
  unfold frame
  rfl

theorem frame_symm_apply (t θ : ℝ) (p : Point) :
    (frame t θ).symm p = (rotate θ).symm p + (t,0,0) := by
  unfold frame
  rfl

theorem frame_image (t θ : ℝ) (V : Set Point) :
    frame t θ '' V = rotate θ '' shifted (t,0,0) V := by
  let U := Homeomorph.subRight ((t,0,0) : Point)
  have hU : U '' V = shifted (t,0,0) V := (congrFun U.preimage_symm V).symm
  change (fun p => rotate θ (U p)) '' V = _
  exact (image_image (rotate θ) U V).symm.trans (congrArg (fun W => rotate θ '' W) hU)

/-- The geometric action of the logarithmic boost in the shifted frame. -/
def flow (t θ s : ℝ) (p : Point) : Point :=
  frame t θ (boost (Real.exp s) ((frame t θ).symm p))

theorem isOpen_boost_image {r : ℝ} (hr : 0 < r) {V : Set Point} (hV : IsOpen V) :
    IsOpen (boost r '' V) := by
  have he : boost r '' V = boost r⁻¹ ⁻¹' V := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa only [mem_preimage,boost_inv hr] using hq
    · intro hp
      exact ⟨boost r⁻¹ p,hp,by simpa only [inv_inv] using boost_inv (inv_pos.mpr hr) p⟩
  rw [he]
  exact hV.preimage (continuous_boost _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn
end
