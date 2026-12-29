module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Field
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Kernel

/-! Place the component law and the canonical radial kernel in one chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open Stress (magneticExtension)
open Stress.Insertion.Radial (BoundedOrbit)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {Y : FieldLaw 2} {Δ η c C : ℝ}

theorem chart (h : Reheat.Realization S b a z Y) (hS : IsRawField S) (hs : Scales Y Δ)
    (hc : Conformal (Reheat.componentKernel Y) Δ)
    (hg : Reheat.Growth η c C) (hη : 0 < η) (hc' : 0 < c) (hC : 0 < C)
    (ho : BoundedOrbit (magneticExtension (Reheat.componentKernel Y)) Δ) :
    Chart (unitLaw Y) (Reheat.componentKernel Y) Δ := by
  obtain ⟨hr,hm,hl,_⟩ := field h hS hs hc hg hη hc' hC
  exact ⟨hr, hm, hl, Sphere.conformal h hS hs hc, ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
