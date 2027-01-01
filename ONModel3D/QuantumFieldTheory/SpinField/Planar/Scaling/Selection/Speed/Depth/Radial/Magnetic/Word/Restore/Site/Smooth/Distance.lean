module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Smooth.State
import Mathlib.Tactic.Linarith

/-! The unit normalization controls one-point norms and all differences of
points contained in a small central ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry (interaction_radius radius_smul radius_pos)
open Critical.Interaction (Kernel UnitTwoPoint)
open Insertion.Radial (state Good inv_radius axisTime radius_axisTime)
open Chain.Scale.Report.Gain.Joining
open Spherical (Hall Data)
open Network.Diagram (radius_triangle radius_distance_comm)
open scoped RealInnerProductSpace Topology Classical

variable {μ : FieldLaw 2} {K : Kernel 2} {δ L : ℝ} {i : Fin 2}
    {x y : Point 2} {X Y : Config 2 1} (s : Data μ K δ)

include s in
theorem state_norm (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hx : Good X) (hl : L ≤ 1/2) (ha : radius (X 0) ≤ L) (i : Fin 2) :
    ‖stateAt K δ i X‖ ≤ 5 := by
  have hp := (radius_pos (hx.2.1 0)).le.trans ha
  have he := (abs_le.mp (state_close s hu hd hd' hx hx hl ha ha i)).2
  rw [real_inner_self_eq_norm_sq] at he
  exact le_of_sq_le_sq (by linarith only [he,pow_le_pow_left₀ hp hl 2]) (by norm_num)

include s in
theorem state_distance (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hx : Good X) (hy : Good Y) (hl : L ≤ 1/2)
    (ha : radius (X 0) ≤ L) (hb : radius (Y 0) ≤ L) (i : Fin 2) :
    ‖stateAt K δ i X - stateAt K δ i Y‖ ≤ 16 * L := by
  have hp := (radius_pos (hx.2.1 0)).le.trans ha
  have h₁ := (abs_le.mp (state_close s hu hd hd' hx hx hl ha ha i)).2
  have h₂ := (abs_le.mp (state_close s hu hd hd' hy hy hl hb hb i)).2
  have h₃ := (abs_le.mp (state_close s hu hd hd' hx hy hl ha hb i)).1
  rw [real_inner_self_eq_norm_sq] at h₁ h₂
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real]
  linarith only [h₁,h₂,h₃]

theorem axis_point (hL : 0 < L) (hl : L ≤ 1/2) :
    ∃ X : Config 2 1, Good X ∧ radius (X 0) ≤ L := by
  let X : Config 2 1 := fun _ => L • axisTime
  have he : radius (X 0) = L := by
    rw [show X 0 = L • axisTime from rfl,radius_smul hL.le,radius_axisTime,mul_one]
  refine ⟨X,good_single ?_ (he.trans_lt (by linarith only [hl])),he.le⟩
  intro h
  rw [h] at he
  exact hL.ne (by simpa [QFTInfra.Foundation.radius] using he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
