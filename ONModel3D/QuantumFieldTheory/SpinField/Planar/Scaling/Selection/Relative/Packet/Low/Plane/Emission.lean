module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Answer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Cross

/-! Normalize a primary insertion by its own energy. Its pairing
outside is then independent of the aperture. Translations, scalings
and Kelvin inversion act with the matching power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Plane (chamber remote chamber_mem remote_mem)
open Stress.Insertion.Radial (Eigen Lowest UnitRadius)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Annulus.Symmetry.Physical.Translation (shift)
open Recovery.Strong.Magnetic (info_mono)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (Within disk_clear)
open Recovery.Layer.Match.Sphere (rev)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    {z : space Q Δ} {x y : Point 2} {r R : Spacing} {a : Block}
local notation "G" => magneticExtension (normalizedKernel Q)

def emission (d : ℝ) (z : space Q Δ) (x : Point 2) (r : Spacing) : Radial.Ambient Q :=
  (r.val^d)⁻¹ • chart s h x r z

theorem emission_eq (z : space Q Δ) (x : Point 2) (r : Spacing) :
    emission s h d z x r = ((r.val^d)⁻¹ * r.val^3) • insertion s h z x r := by
  rw [emission,insertion,smul_smul,mul_assoc,mul_inv_cancel₀ (pow_ne_zero 3 r.property.ne'),
    mul_one]

theorem emission_unit (z : space Q Δ) (x : Point 2) :
    emission s h d z x unit = insertion s h z x unit := by
  rw [emission_eq,show unit.val = 1 from rfl,Real.one_rpow,one_pow,inv_one,one_mul,one_smul]

theorem emission_norm (z : space Q Δ) (x : Point 2) (r : Spacing) :
    ‖emission s h d z x r‖ = (r.val^d)⁻¹ * ‖z‖ := by
  rw [emission,norm_smul_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg r.property.le _)),
    LinearIsometry.norm_map]

theorem emission_inside (z : space Q Δ) (x : Point 2) (r : Spacing) :
    emission s h d z x r ∈ Radial.interior Q x r :=
  (Radial.interior Q x r).smul_mem _ (chart_inside s x r h z)

theorem emission_outside (z : space Q Δ) (x : Point 2) (r : Spacing) :
    emission s h d z x r ∈ Radial.exterior s x r :=
  (Radial.exterior s x r).smul_mem _ (chart_outside s x r h z)

theorem emission_pair (hz : Eigen G Δ d z) (hr : r.val ≤ R.val)
    {Y : Radial.Ambient Q} (hy : Y ∈ Radial.exterior s x R) :
    ⟪emission s h d z x r,Y⟫ = ⟪emission s h d z x R,Y⟫ := by
  rw [emission,emission,real_inner_smul_left,real_inner_smul_left]
  exact chart_exchange s h hz hr hy

theorem emission_change (hz : Eigen G Δ d z)
    {Y : Radial.Ambient Q} (hy : Y ∈ Radial.exterior s x r)
    (hY : Y ∈ Radial.exterior s x R) :
    ⟪emission s h d z x r,Y⟫ = ⟪emission s h d z x R,Y⟫ := by
  rcases le_total r.val R.val with hr|hr
  · exact emission_pair s h hz hr hY
  exact (emission_pair s h hz hr hy).symm

theorem shift_emission (z : space Q Δ) (y x : Point 2) (r : Spacing) :
    shift s y (emission s h d z x r) = emission s h d z (x+y) r := by
  rw [emission_eq,emission_eq,map_smul,shift_insertion]

theorem scale_emission (z : space Q Δ) (a b : Spacing) (x : Point 2) :
    place s 0 a (emission s h d z x b) =
      a.val^d • emission s h d z (a.val • x) (Dilation.mesh a b) := by
  rw [emission,emission,map_smul]
  change (b.val^d)⁻¹ • place s 0 a (place s x b (realize s h z)) =
    a.val^d • (((a.val*b.val)^d)⁻¹ • place s (a.val • x) (Dilation.mesh a b) (realize s h z))
  rw [scale_place,Real.mul_rpow a.property.le b.property.le,mul_inv,smul_smul,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos a.property d).ne']

theorem emission_separated (z : space Q Δ) (hd : r.val + R.val ≤ radius (x-y)) :
    emission s h d z y R ∈ Radial.exterior s x r := by
  have hc : chamber y R ⊆ remote x r := @disk_clear x y R r (by
    simpa only [add_comm] using hd)
  exact (remote_mem s x r _).mpr
    (((chamber_mem s y R _).mp (emission_inside s h z y R)).mono (info_mono hc))

theorem emission_offset (z : space Q Δ) (x y : Point 2) (r R : Spacing) :
    ⟪emission s h d z x r,emission s h d z y R⟫ =
      ⟪emission s h d z (x-y) r,emission s h d z 0 R⟫ := by
  conv_rhs => rw [← (shift s y).inner_map_map]
  rw [shift_emission,shift_emission,sub_add_cancel,zero_add]

theorem emission_inversion (z : space Q Δ) (ha : Within (remote x r) a) :
    ⟪emission s h d z x r,raw s.regular.products a⟫ =
      answer s h d z (rev r) (raw s.regular.products (image Δ x a)) := by
  have hr : (rev r).val = r.val⁻¹ := rfl
  rw [emission_eq,real_inner_smul_left,inversion_pair s h z ha,response_apply,answer_apply,hr,
    Real.inv_rpow r.property.le,inv_pow,mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero 3 r.property.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
