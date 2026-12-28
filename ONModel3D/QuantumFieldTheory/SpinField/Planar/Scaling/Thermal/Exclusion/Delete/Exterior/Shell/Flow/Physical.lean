module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Ward

/-! Convert the Ward identity on physical space into the scalar
insertion equation. Only one derivative of the mixed reading is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff
open Stress (Tensor)
open Stress.Fixed (contraction contraction_trace_adjustment)
open Stress.WardFlux.Single (Killing)
open MeasureTheory

variable {x y : Point 2} {ρ t : ℝ} {S : Finset (Point 2)}
    {u : Slots} {G : Slots → ℝ → ℝ} {Q : Point 2 → Tensor}

structure Physical (G : Slots → ℝ → ℝ) (u : Slots) (ρ t : ℝ)
    (Q : Point 2 → Tensor) : Prop where
  tensor : stress Q
  value : Primary G u ρ t Q
  continuous : ∀ x ∈ region (Point 2), x ∉ Packing.sites u → ContinuousAt Q (chart ρ t x)

theorem Physical.insert (h : Physical G u ρ t Q) (hr : Ready ρ t)
    (hd : HasDerivAt (G u) (∫ y, work Q (field (Packing.sites u) ρ t) y) t) :
    Regular G u t ∧ HasDerivAt (G u) (∫ y, integrand G u ρ t y) t :=
  ⟨h.value.regular hr h.continuous,hd.congr_deriv (hr.change h.tensor h.value)⟩

theorem ward (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, Ready ρ t)
    (h : ∀ u : Slots, Valid u → ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ Q : Point 2 → Tensor,
      Physical G u ρ t Q ∧ HasDerivAt (G u) (∫ y, work Q (field (Packing.sites u) ρ t) y) t) :
    Ward ρ G := by
  intro u hu t ht
  obtain ⟨Q,hq,hd⟩ := h _ hu _ ht
  exact hq.insert (hr t ht) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
