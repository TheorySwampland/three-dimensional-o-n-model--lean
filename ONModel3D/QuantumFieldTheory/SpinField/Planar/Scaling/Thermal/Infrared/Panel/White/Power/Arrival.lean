module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Crosses
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit.Definition

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Arrival

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Ramp (Gap ball ball_mono)
open Equator.Window.Ramp.Budget.Geometry (core belt core_cover allowed_subset)
open Equator.Window.Bridge.Mesh (short unit threshold core_empty)
open NonGaussian.Relative (clock)

variable {η σ γ : ℝ}

theorem crosses (ht : Current.BoundedTwist)
    (hη : 0 < η) (hσ : 100*η ≤ σ/2) (hσ' : σ/2 ≤ 1)
    (hγ : 0 < γ) (hγ' : 100*γ ≤ η) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : Length.Band) {R i : ℕ} {D Λ : Finset Site} {c : Site}
      (t : Grid (XY.freeState β) R N) (g : Gap c R D), (R:ℝ)*m β ≤ 1 →
      t.r = 2^i → t.σ = σ → 1/g.width ≤ N^γ → g.Q ⊆ move c (box (2*R)) →
      Bridge.Transit β g Λ N η k →
      Crosses (XY.freeState β) (Length.in_band β.property).1.le g ∅ (t.V (t.U g ∅)) Λ t.r
        (threshold (XY.freeState β) t.r N η) (1/N^k) := by
  filter_upwards [Bridge.Mesh.words ht hη hσ hσ' hγ hγ' k] with N h
  intro β R i D Λ c t g hm hr hs hw hQ htr a b ha hb
  have hx := ball_mono g.first.le (g.inside ha)
  have hy := fun h => Finset.disjoint_left.mp g.outside hb (ball_mono g.third.le h)
  have hY := hQ hb
  obtain ⟨f,hf,hf'⟩ := htr a b hx hy hY
  have hR := t.ratio
  rw [hr,Nat.cast_pow,Nat.cast_two] at hR
  have hv : t.V (t.U g ∅) ⊆ core g ∅ t.w := allowed_subset
  have he := t.loss (core_cover g ∅ t.w)
  rw [hs] at he
  have hu := h β (J := ∅) (w := t.w) (V := t.V (t.U g ∅)) (Λ := Λ) g hm hR hw hv he
  rw [core_empty] at hu
  have hsub : short ∅ (belt g) f (unit (XY.freeState β) R/N^η) ⊆
      {u | (clock f).spent (belt g) u < unit (XY.freeState β) R/N^η} := fun _ h => h.2
  rw [hr]
  exact hu a b f hf hx hy hY ((measureReal_mono hsub).trans hf')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Arrival
