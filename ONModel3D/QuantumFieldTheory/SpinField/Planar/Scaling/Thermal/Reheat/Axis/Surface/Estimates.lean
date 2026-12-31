module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Geo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Decay.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Fee.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Fee.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Slit.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Chance.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Fee

/-! Collect the measured estimates on the given thermal mesh. The
identification of scalar operators uses the remote disk estimate
before applying transverse locality to a curved slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Critical Filter Real NonGaussian
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open Equator.Loop.Time
open scoped Topology

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {G : Ground H} {b : ℕ → Length.Band}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
  {S : LatticeFamily} {a z : ℕ → Spacing} {μ : FieldLaw 2}

theorem mesh_mass (h : Reheat.Realization S b a z μ) (he : ∀ n, (a n).val = (exp (t n))⁻¹)
    (hu : (U : Filter ℕ) ≤ atTop) :
    Tendsto (fun i => exp (t i) * Thermal.m (b i)) U (𝓝 0) :=
  (h.mass.mono_left hu).congr fun n => by rw [he n,inv_inv]

namespace Geo

variable (g : Geo b t U V G)

include g in
theorem estimates (ht : Current.BoundedTwist)
    (hz : Tendsto (fun i => exp (t i) * Thermal.m (b i)) U (𝓝 0)) :
    Estimates b t U := by
  have hD := drift_input ht
  obtain ⟨C,d,a⟩ := hD.panels
  have hm := Sheet.moment ht
  have hp := price hD.block hm hD.amplitude g.ht hz
  have hd := Decay.distant (Guard.island (Guard.slit_of_twist ht) hm small_bound)
    (Guard.thin ht) hz g.ht
  refine ⟨hp,hd,Rim.bounds hD.block hD.amplitude a g.ht,a.rectangles b g.ht,?_⟩
  have hF := fitted_localization (b := b) (N := G.net) (Ω := G.vacuum) g.ht g.hV g.hr ⟨g.W,g.hw,g.hl⟩
  have hi := hF.irreducible (G := G) g.hV hd g.ho
  exact Slit.fees (Guard.corner ht) (Guard.dense_of_twist ht) hD hm small_bound g.ht hz
    (fun f _ hr => Slit.thin g.ht g.hV hp hF.unit g.hm g.K g.hT g.R g.hc hi g.pairs g.he f hr)

include g in
theorem calm_spacetime (ht : Current.BoundedTwist) (h : Reheat.Realization S b a z μ)
    (he : ∀ n, (a n).val = (exp (t n))⁻¹) (hu : (U : Filter ℕ) ≤ atTop)
    (hc : Contact.Calm b t) : Nonempty (Spacetime G) := by
  obtain ⟨_,_,a⟩ := (drift_input ht).panels
  exact g.spacetime (g.estimates ht (mesh_mass h he hu)) a hu hc

end Geo

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
