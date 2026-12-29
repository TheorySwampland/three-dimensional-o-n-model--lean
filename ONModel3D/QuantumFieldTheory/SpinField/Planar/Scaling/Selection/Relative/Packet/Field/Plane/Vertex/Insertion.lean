module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen

/-! The normalized cubic state gives a local insertion on every
sphere. Its pairing with an exterior observer is independent
of the aperture used to realize the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open Critical.Interaction (radius)
open NonGaussian (betaChi)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Stress.Insertion.Radial (Eigen UnitRadius)
local notation "G" => magneticExtension (normalizedKernel Q)

variable (h : Joint Q)

def insertion (z : space Q Δ) (x : Point 2) (r : Spacing) :=
  (r.val^3)⁻¹ • chart s h x r z

theorem insertion_norm (z : space Q Δ) (x : Point 2) (r : Spacing) :
    ‖insertion s h z x r‖ = (r.val^3)⁻¹ * ‖z‖ := by
  rw [insertion,norm_smul_of_nonneg (inv_nonneg.mpr (pow_nonneg r.property.le _)),
    LinearIsometry.norm_map]

theorem insertion_inside (z : space Q Δ) (x : Point 2) (r : Spacing) :
    insertion s h z x r ∈ Radial.interior Q x r :=
  (Radial.interior Q x r).smul_mem _ (chart_inside s x r h z)

theorem insertion_outside (z : space Q Δ) (x : Point 2) (r : Spacing) :
    insertion s h z x r ∈ Radial.exterior s x r :=
  (Radial.exterior s x r).smul_mem _ (chart_outside s x r h z)

variable {z : space Q Δ} {x : Point 2} {r R : Spacing}

theorem insertion_pair (hz : Eigen G Δ 3 z) (hr : r.val ≤ R.val)
    {Y : Radial.Ambient Q} (hy : Y ∈ Radial.exterior s x R) :
    ⟪insertion s h z x r,Y⟫ = ⟪insertion s h z x R,Y⟫ := by
  let t : Spacing := ⟨r.val/R.val,div_pos r.property R.property⟩
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one R.property).mpr hr⟩
  have he : r.val = R.val*t.val := (mul_div_cancel₀ _ R.property.ne').symm
  have hc := Radial.crossed s x he ht.2 ⟨_,chart_inside s x r h z⟩ ⟨_,hy⟩
  rw [chart_inward,hz _ ht,Real.rpow_ofNat,real_inner_smul_left] at hc
  rw [insertion,insertion,real_inner_smul_left,real_inner_smul_left,hc,chart_outer s x R h z ⟨_,hy⟩]
  rw [he,mul_pow,mul_inv,mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero 3 t.property.ne')]

theorem insertion_change (hz : Eigen G Δ 3 z)
    {Y : Radial.Ambient Q} (hy : Y ∈ Radial.exterior s x r)
    (hY : Y ∈ Radial.exterior s x R) :
    ⟪insertion s h z x r,Y⟫ = ⟪insertion s h z x R,Y⟫ := by
  rcases le_total r.val R.val with hr|hr
  · exact insertion_pair s h hz hr hY
  exact (insertion_pair s h hz hr hy).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
