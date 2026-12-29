module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Raise

/-! The assignment of a share of the total error is measurable
on the next exterior layer. Each weighted moment can therefore be
compared to an ordinary moment at the preceding radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {A : Cost} {r n t k p : ℕ} {B K T : ℝ}

namespace Local

variable (h : Local b A)
include h

theorem read (ht : n ≤ t) (hr : 2*r ≤ n) (i : ↥(box n)) :
    DependsOn (row A r n t i) (Tower.wall t : Set Site) := by
  have hx : i.val ∈ move 0 (box t) := by
    rw [centered]
    exact Critical.Cut.box_subset ht i.property
  have hi := Ramp.Budget.Trial.Relay.Distance.inner (hr.trans ht) hx
  rw [centered] at hi
  exact h.wall hi

theorem row_continuous (r t : ℕ) (i : ↥(box n)) : Continuous (row A r n t i) :=
  h.continuous _ _

theorem row_nonneg (r t : ℕ) (i : ↥(box n)) (σ : Ω) : 0 ≤ row A r n t i σ :=
  h.nonneg _ _ _

theorem row_le (r t : ℕ) (i : ↥(box n)) (σ : Ω) :
    row A r n (256*t) i σ ≤
      ∫ τ, row A r n t i τ ∂(updateLaw b (box (2*(256*t))) σ).toMeasure :=
  h.compare (Critical.Cut.box_subset (by omega : 2*t ≤ 2*(256*t))) σ

theorem share (ht : n ≤ t) (hr : 2*r ≤ n) (B : ℝ) (i : ↥(box n)) :
    DependsOn (weight B (row A r n t) i) (Tower.wall t : Set Site) := by
  intro σ τ he
  have he' (j : ↥(box n)) := h.read ht hr j he
  simp only [weight,he']

theorem row_power (ha : Passage K) (ht : n ≤ t) (hn : 1 ≤ n) (hr : 2*r ≤ n)
    (hk : 2 ≤ k) (hB : 0 < B) (i : ↥(box n)) :
    let g := weight B (row A r n (256*t)) i
    (∫ σ, (Real.sqrt (row A r n (256*t) i σ))^k * g σ
      ∂(Spatial.reference b (256*t) 0).toMeasure) ≤
      K * (∫ σ, (Real.sqrt (row A r n t i σ))^k ∂(Spatial.reference b t 0).toMeasure) *
        ∫ σ, g σ ∂(outer b t).toMeasure :=
  ha b t (hn.trans ht) _ _ _ (h.row_continuous _ _ i) (h.row_continuous _ _ i)
    (continuous_weight hB (h.row_continuous _ _) (h.row_nonneg _ _) i)
    (h.row_nonneg _ _ i) (weight_nonneg hB (h.row_nonneg _ _) i)
    (h.read ht hr i) (h.share (show n ≤ 256*t by omega) hr _ i) (h.row_le _ _ i) k hk

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
