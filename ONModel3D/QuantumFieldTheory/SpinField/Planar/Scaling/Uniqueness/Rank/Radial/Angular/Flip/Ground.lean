module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Flip

/-! The half-turn is the spatial map of an orthogonal frame.
It commutes with every band projection and fixes the centered
antipodal trace before projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

open Thermal.Dose
open Thermal.Infrared
open Thermal.Dose.Neutral.Dipole (shot_axis base fixed)

theorem flip_ground {K : Kernel 2} {Δ : ℝ} (g : Geometry K Δ) (i : Fin 3) (e : ℝ) :
    Leg.flip K Δ i (Channel.ground g e) = Channel.ground g e := by
  have he := Energy.cut_frame g.conformal g.bounded e
    (plane_orthogonal (Leg.pair_lt i).ne (-Real.pi)) (base K Δ)
  let T := Energy.cut g.conformal g.bounded e
  change T (Leg.flip K Δ i (base K Δ)) = Leg.flip K Δ i (T (base K Δ)) at he
  rw [fixed g] at he
  rw [Channel.ground,shot_axis (by norm_num) (by norm_num),map_smul]
  exact congrArg (((1/2:ℝ)^e)⁻¹ • ·) he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
