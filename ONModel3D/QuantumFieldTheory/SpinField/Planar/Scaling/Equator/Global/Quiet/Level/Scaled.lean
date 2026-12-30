module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Physical

/-! The planar nets of quiet centres are dilation covariant, so the strong
source tables at conformal laws are the only input for the level. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction MeasureTheory NonGaussian Real Set StatisticalMechanics
open Loop (Weight patch)
open Loop.Time
open Rigid.Special (primaryLaws)
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {η : ℝ × ℝ → ℝ} {α b c C γ : ℝ} {T : ℕ → ℝ}

/-- Every physical planar net of a cluster law has the dilations. -/
theorem scaled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (P : FieldLaw 2) : Scaled hν hS p P := by
  intro t ht hl hn U hu W hW G K hD hR s hs
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  exact Rigid.Special.Axis.Dilation.physical_planar hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (t n)) K hD hR s hs

/-- Quiet windows of the critical state have the level fixed by the law. -/
theorem quiet_of_table (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hr : Ready (Plane.entropy ν) α b c T C γ)
    (hw : Weight η) (hn : 0 ≤ η) (hη : tsupport η ⊆ patch)
    (hF : centres (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table (potential (Plane.entropy ν) α b) c) T (width 2048) ⊆ primaryLaws ν S p)
    (hs : ∀ P ∈ primaryLaws ν S p, Sourced hν hS hp P η) :
    Equator.Quiet (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table (potential (Plane.entropy ν) α b) c) T (width 2048)
      (centres (law ν S (probeUnit ν S p) ∘ spacing)
        (Window.table (potential (Plane.entropy ν) α b) c) T (width 2048))
      (fun P => -part hν hS hp P) :=
  quiet_of_source hν hS hp hr hw hn hη hF (fun P _ => scaled hν hS p P) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
