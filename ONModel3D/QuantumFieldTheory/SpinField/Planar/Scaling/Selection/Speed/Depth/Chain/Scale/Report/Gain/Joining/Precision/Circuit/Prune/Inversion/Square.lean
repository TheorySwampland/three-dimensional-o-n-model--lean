module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Exterior

/-! Identify the radial square of a bounded positive cylinder with the actual joint integral of its Kelvin pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion

open Critical MeasureTheory Filter
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (Punctured offPole invertObservation invert_cylinder kelvin_test_support kelvin_joint_law)
open Recovery.Strong.Magnetic (record info info_le info_mono evaluate)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Layer.Match.Sphere (unit)
open Transformation.Vector (lift lift_inversion)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open scoped RealInnerProductSpace Classical

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
    {X Y X' Y' : Field 2 → ℝ}

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

theorem Doubles.punctured (h : Doubles Δ X Y) : Measurable[info offPole] Y := by
  obtain ⟨n,f,hf,h₀,g,hg,_,rfl⟩ := h
  let _ : MeasurableSpace (Field 2) := info offPole
  refine hg.comp (Measurable.of_eval fun i => ?_)
  obtain ⟨hc,ht,_⟩ := lift_inversion (kelvin_acts Δ) (hf i) (h₀ i)
  refine evaluate hc ?_
  intro x hx he
  change x = 0 at he
  exact ht (he ▸ hx)

include s in
theorem Doubles.read_square (h : Doubles Δ X Y) (hx : Annulus.Local unit X)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    ‖hx.read s‖^2 = ∫ ω, X ω * Y ω ∂ρ := by
  have hm := h.punctured
  have hi : MemLp Y 2 ρ :=
    MemLp.of_bound ((hm.mono (info_le _) le_rfl).aestronglyMeasurable) 1
      (.of_forall fun ω => (Real.norm_of_nonneg (hy ω).1).le.trans (hy ω).2)
  have hh : AEStronglyMeasurable[info offPole] (hi.toLp Y) ρ :=
    hm.stronglyMeasurable.aestronglyMeasurable.congr hi.coeFn_toLp.symm
  let v : Punctured s := ⟨hi.toLp Y,Annulus.region_ae s.regular hh⟩
  have hin : invertObservation s (includeUnit s (hx.vector s)) = v := by
    obtain ⟨n,f,hf,h₀,g,hg,he,hr⟩ := h
    exact invert_cylinder s f hf h₀ g hg _ _
      ((hx.represents s).trans (EventuallyEq.of_eq he))
      (hi.coeFn_toLp.trans (EventuallyEq.of_eq hr))
  rw [← real_inner_self_eq_norm_sq,Annulus.Local.read,kelvin_inner,hin,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx.represents s,hi.coeFn_toLp] with ω h₁ h₂
  change ⟪(hx.vector s).val ω,(hi.toLp Y) ω⟫ = _
  rw [h₁,h₂,Real.inner_apply,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion
end
