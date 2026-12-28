module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Degree.Bound

/-! Once the actual second rate at the origin is strictly below two,
the finite-degree test applies to the unit readings of this law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision
open FirstZero.Orbit (Cycle unitReading)

variable {ν : Path} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2}
    {q : Cycle} {Γ : Ring.Gauge}

theorem SelectedAt.finite_degree (h : SelectedAt ν X z μ Γ q) :
    ∃ d : ℕ, Terminal.Degree (unitReading μ) d := by
  obtain ⟨s,hs,hs',he⟩ := Flow.parameter_at h
  have hr := Flow.origin_rates_at h
  rw [he] at hr
  have hc := Folded.comparison_of_rates h hs hs' hr
  obtain ⟨d,hd,_⟩ := Terminal.degree_of_comparison h.toSnapshot.unit_nonneg h.toSnapshot.unit_zero
    h.first (fun k => by simpa using h.toSnapshot.unit_step h.first k) hs' hc
  exact ⟨d,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
