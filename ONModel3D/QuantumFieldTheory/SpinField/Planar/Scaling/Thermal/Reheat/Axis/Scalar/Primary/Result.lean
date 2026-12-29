module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Lowest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Vacuum

/-! On a conformal thermal law the scalar primitive vanishes.
Only its own spatial and internal invariance and the trace-free
tensor identity are used. The energy-one gap follows from the
moving rows, with no assumed bound in the mirror-odd sector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Stress (magneticExtension)
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (Internal)

variable {S : LatticeFamily} {Q : FieldLaw 2} {Δ D : ℝ} {F : Entries}

theorem Primitive.zero {G : ScalarStressKernel 2 (Fin 2)} (v : Primitive G Δ F)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hgap : ∀ x : Space G Δ, Eigen G Δ 1 x → Internal x → x = 0) : v.scalar = 0 := by
  have hl := lowest_of_scalar hc hb hgap v.dimension v.internal v.fixed
  obtain ⟨r,hr⟩ := exists_regular
  refine zero_of_trace hc hb v.dimension hl (invariant_test hc hb v.dimension v.fixed)
    v.trace hr (gradient_raised hc hb v.dimension v.degree ?_ hr)
  intro a j
  exact v.gradient hc hb a.label (Stress.Fusion.Odd.Layer.centered_outer a) j

def Germs (Q : FieldLaw 2) (F : Entries) : Prop :=
  ∀ Δ : ℝ, 1/2 < Δ → Δ < 3/4 → Scales Q Δ → Conformal (componentKernel Q) Δ →
    Nonempty (Primitive (magneticExtension (componentKernel Q)) Δ F)

theorem Germs.zero {B : Reflection Q} (g : Germs Q F) (h : Bounds B F D)
    (hS : IsRawField S) (hQ : Q ∈ family S) (hl : 1/2 < Δ) (hu : Δ < 3/4)
    (hs : Scales Q Δ) (hc : Conformal (componentKernel Q) Δ) : h.amplitude = 0 := by
  obtain ⟨v⟩ := g Δ hl hu hs hc
  have d := Infrared.Sphere.geometry hS hQ hs (by linarith only [hl]) hc
  have he := v.zero d.conformal d.bounded fun _ => Even.gap hS hQ hs hl hc
  exact h.zero (v.vanishes he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
