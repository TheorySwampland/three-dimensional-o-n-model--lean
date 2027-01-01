module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe
public import NonzeroQFT.RegularityNativeMirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window

/-! Compact exponential sources in the magnetic unit. Pulling back along
the axial normalization recovers the original source strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real
open QFTInfra.Foundation (Point)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Selection.Letter.Packet.Field
open Recovery.Strong.Magnetic (evaluate)
open Stress.Geometry.Probe (component_compact component_support)

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

def pair (f : RealTest) : RealTest :=
  f + (coordinateFieldMirror 0).reflectTest f

theorem pair_compact {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(pair f) :=
  hf.add (hf.comp_homeomorph (coordinateFieldMirror 0).reflect.toHomeomorph)

theorem pair_support {f : RealTest} {u : ℝ}
    (h : ∀ x ∈ tsupport ⇑f, u < x 0) (x : Point 2) (hx : x ∈ tsupport ⇑(pair f)) :
    u < |x 0| := by
  rcases tsupport_add ⇑f ⇑((coordinateFieldMirror 0).reflectTest f) hx with hx | hx
  · exact (h x hx).trans_le (le_abs_self _)
  have he := h _ (tsupport_comp_subset_preimage ⇑f (coordinateFieldMirror 0).reflect.continuous hx)
  rw [coordinateFieldMirror_reflect_apply,ite_eq_left rfl] at he
  exact he.trans_le (neg_le_abs _)

include s in
theorem packet_mem (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    MemLp (fun ω => exp (Level.value (c / gain Q) f ω)) 2 (normalizedLaw Q).toMeasure := by
  let g := (c / gain Q) • componentTest (N := 2) 0 f
  have hg : HasCompactSupport ⇑g :=
    (component_compact 0 hf).smul_left (f := fun _ => c / gain Q)
  refine (Stress.Shear.Net.Law.memLp_exp s.regular hg).mono'
    (continuous_exp.measurable.comp (value_measurable _ _)).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_exp]
  apply exp_le_exp.mpr
  unfold g
  rw [map_smul]
  exact le_abs_self _

def packet (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) : Radial.Ambient Q :=
  (packet_mem s c f hf).toLp _

theorem packet_ae (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ⇑(packet s c f hf) =ᵐ[(normalizedLaw Q).toMeasure]
      fun ω => exp (Level.value (c / gain Q) f ω) :=
  (packet_mem s c f hf).coeFn_toLp

theorem packet_pull (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    (fun ω => packet s c f hf (gain Q • ω)) =ᵐ[Q.toMeasure]
      fun ω => exp (Level.value c f ω) := by
  refine ((Sphere.scale_law Q (gain Q)).quasiMeasurePreserving.ae_eq_comp
    (packet_ae s c f hf)).trans (.of_forall fun ω => ?_)
  simp only [Function.comp_apply,Level.value,smul_smul,div_mul_cancel₀ _ s.positive.ne']

theorem packet_outside (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f)
    {x : Point 2} {r : Spacing} (h : tsupport ⇑f ⊆ Plane.remote x r) :
    packet s c f hf ∈ Radial.exterior s x r := by
  apply (Plane.remote_mem s x r _).mpr
  have hm : Measurable[Recovery.Strong.Magnetic.info (Plane.remote x r)]
      (Level.value (c / gain Q) f) :=
    measurable_const.mul (evaluate (component_compact 0 hf) ((component_support _ _).trans h))
  exact (continuous_exp.measurable.comp hm).stronglyMeasurable.aestronglyMeasurable.congr
    (packet_ae s c f hf).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
