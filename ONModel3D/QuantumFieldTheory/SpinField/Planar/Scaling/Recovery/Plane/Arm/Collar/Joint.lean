module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Density.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Density.Law
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exterior

/-! The joint law of two separated windows in coordinates sampled
independently given their common record. The law has a square-integrable
root, which represents the true vacuum in the physical ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index mesh)
open Scaling.Equator.Contact.Outer.Multiply
open Product (Code Chart)
open NonGaussian (betaChi)
open scoped Topology

/-- The chart whose event is the support of a density root. -/
def Codes.support {μ : FieldLaw 2} {X Y : Set ℂ} (C : Codes μ X Y)
    (k : Code × (Fin 2 → Code) → ℝ) (hk : Measurable k) : Chart (Fin 2) Code Code :=
  C.chart {z | 0 < k z} (measurableSet_lt measurable_const hk)

/-- Two separated windows in the ultraproduct. The codes read the common
record and the records that omit one window, and k is the root of the
density of their true joint law. -/
structure Joint {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) (π : ℕ → Ξ → SpinConfiguration 2)
    (G : Ξ → Field 2) (a : ℕ → Spacing) (U : Ultrafilter ℕ) (μ : FieldLaw 2) (V : Ultrafilter Index)
    {X Y : Set ℂ} (hd : Disjoint X Y) where
  codes : Codes μ X Y
  k : Code × (Fin 2 → Code) → ℝ
  measurable_k : Measurable k
  nonneg : ∀ z, 0 ≤ k z
  root_memLp : MemLp (fun z => (k z : ℂ)) 2 (codes.support k measurable_k).law
  ι : (codes.support k measurable_k).space →ₗᵢ[ℂ] Light.Ultra.Space V Light.Wave.Layer
  read : ∀ w : Word ρ π G a U codes,
    ι (w.value _ (measurableSet_lt measurable_const measurable_k)) = pairVector V a X Y hd w.b w.c
  act : ∀ (w : Word ρ π G a U codes) x,
    ι (w.act _ (measurableSet_lt measurable_const measurable_k) x) =
      Magnetic.op V w.b (Magnetic.op V w.c (ι x))
  vacuum : ι (root_memLp.toLp _) = Light.Ultra.vector V Light.Wave.state
  law : μ.toMeasure.map codes.joint =
    (codes.support k measurable_k).law.withDensity fun z => ENNReal.ofReal (k z ^ 2)

namespace Codes

variable {μ : FieldLaw 2} {X Y : Set ℂ} (C : Codes μ X Y) (s : Set (Code × (Fin 2 → Code)))
    (hs : MeasurableSet s)

theorem chart_base : (C.chart s hs).base = μ.toMeasure.map C.c := rfl

/-- The common record and one slot have their true joint law. -/
theorem chart_slot (i : Fin 2) :
    (C.chart s hs).base.compProd ((C.chart s hs).slot i) = μ.toMeasure.map (C.slot i) := by
  have hm : Measurable (C.slot i) := C.ambient_c.prodMk (C.ambient_x i)
  have : IsProbabilityMeasure (μ.toMeasure.map (C.slot i)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hf : (μ.toMeasure.map (C.slot i)).fst = μ.toMeasure.map C.c :=
    Measure.fst_map_prodMk C.ambient_c (C.ambient_x i)
  change (μ.toMeasure.map C.c).compProd (μ.toMeasure.map (C.slot i)).condKernel = _
  rw [← hf]
  exact Measure.disintegrate _ _

end Codes

namespace Joint

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → SpinConfiguration 2}
    {G : Ξ → Field 2} {a : ℕ → Spacing} {U : Ultrafilter ℕ} {μ : FieldLaw 2} {V : Ultrafilter Index}
    {X Y : Set ℂ} {hd : Disjoint X Y} (J : Joint ρ π G a U μ V hd)

/-- The conditional product chart with the support of the true law. -/
abbrev q : Chart (Fin 2) Code Code := J.codes.support J.k J.measurable_k

/-- The true joint law is absolutely continuous with respect to the conditional product. -/
theorem absolutelyContinuous : μ.toMeasure.map J.codes.joint ≪ J.q.law := by
  rw [J.law]
  exact withDensity_absolutelyContinuous _ _

end Joint

theorem exists_joint {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) (hd : Disjoint X Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrX : Regular ρ ν μ π G a X) (hrY : Regular ρ ν μ π G a Y)
    (hrZ : Regular ρ ν μ π G a (X ∪ Y)) (C : Codes μ X Y) :
    ∃ J : Joint ρ π G a U μ (Light.Plane.nested U W) hd, J.codes = C := by
  have hi := Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ h => Light.Slab.Band.estimate.strip hν hW (ht.mono_left h))
  have hv := Light.Plane.nested_le U hW
  obtain ⟨ι,hι⟩ := exists_embedding r hν hS ha hl hn hu hv hd hZ hrX hrY hrZ C Set.univ MeasurableSet.univ
  obtain ⟨x,hx,hvac⟩ := exists_root r hν hS ha hl hn hu ht he hi hv hoX hbX hXY hd hZ hrX hrY hrZ C
    Set.univ MeasurableSet.univ ι (fun w => (hι w).1)
  obtain ⟨k,hk,hk₀,hk₂,rfl⟩ := positive_function hx
  exact ⟨{
    codes := C
    k := k
    measurable_k := hk
    nonneg := hk₀
    root_memLp := hk₂
    ι := ι
    read := fun w => (hι w).1
    act := fun w => (hι w).2
    vacuum := hvac
    law := density_law C hν r.mesh r.field hv Set.univ MeasurableSet.univ
      (exists_word r hν hS ha hl hn hu hrX hrY C) ι (fun w => (hι w).2) hk₂ hvac },rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
