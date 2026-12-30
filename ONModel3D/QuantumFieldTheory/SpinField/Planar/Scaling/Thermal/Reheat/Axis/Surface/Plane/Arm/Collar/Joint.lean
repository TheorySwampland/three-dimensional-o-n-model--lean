module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Joint

/-! Two separated windows represented in the ultraproduct of the thermal rows, with their true density root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index mesh)
open Scaling.Equator.Contact.Outer.Multiply
open Recovery.Plane.Arm.Product (Code Chart)
open NonGaussian (betaChi)
open scoped Topology

/-- Two separated windows in the ultraproduct. The codes read the common
record and the records that omit one window, and k is the root of the
density of their true joint law. -/
structure Joint (β : ℕ → Length.Band) {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) (π : ℕ → Ξ → SpinConfiguration 2)
    (G : Ξ → Field 2) (a : ℕ → Spacing) (U : Ultrafilter ℕ) (μ : FieldLaw 2) (V : Ultrafilter Index)
    {X Y : Set ℂ} (hd : Disjoint X Y) where
  codes : Codes μ X Y
  k : Code × (Fin 2 → Code) → ℝ
  measurable_k : Measurable k
  nonneg : ∀ z, 0 ≤ k z
  root_memLp : MemLp (fun z => (k z : ℂ)) 2 (codes.support k measurable_k).law
  ι : (codes.support k measurable_k).space →ₗᵢ[ℂ] Light.Ultra.Space V Light.Wave.Layer
  read : ∀ w : Word ρ π G a U codes,
    ι (w.value _ (measurableSet_lt measurable_const measurable_k)) = pairVector β V a X Y hd w.b w.c
  act : ∀ (w : Word ρ π G a U codes) x,
    ι (w.act _ (measurableSet_lt measurable_const measurable_k) x) =
      Magnetic.op V w.b (Magnetic.op V w.c (ι x))
  vacuum : ι (root_memLp.toLp _) = Light.Ultra.vector V (Surface.state β)
  law : μ.toMeasure.map codes.joint =
    (codes.support k measurable_k).law.withDensity fun z => ENNReal.ofReal (k z ^ 2)

namespace Joint

variable {β : ℕ → Length.Band} {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → SpinConfiguration 2}
    {G : Ξ → Field 2} {a : ℕ → Spacing} {U : Ultrafilter ℕ} {μ : FieldLaw 2} {V : Ultrafilter Index}
    {X Y : Set ℂ} {hd : Disjoint X Y} (J : Joint β ρ π G a U μ V hd)

/-- The conditional product chart with the support of the true law. -/
abbrev q : Chart (Fin 2) Code Code := J.codes.support J.k J.measurable_k

/-- The true joint law is absolutely continuous with respect to the conditional product. -/
theorem absolutelyContinuous : μ.toMeasure.map J.codes.joint ≪ J.q.law := by
  rw [J.law]
  exact withDensity_absolutelyContinuous _ _

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
end
