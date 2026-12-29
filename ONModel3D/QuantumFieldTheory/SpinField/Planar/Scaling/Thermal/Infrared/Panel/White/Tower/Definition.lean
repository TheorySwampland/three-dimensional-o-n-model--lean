module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Spatial

/-! Local prediction losses used in the nested boxes. The update
comparison is pointwise and the observables read a single exterior
layer, including for translated inner windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window
open scoped Topology
local notation "Ω" => SpinConfiguration 2

abbrev Cost := Finset Site → Finset Site → Ω → ℝ

structure Local (b : Length.Band) (A : Cost) : Prop where
  continuous : ∀ D C, Continuous (A D C)
  nonneg : ∀ D C σ, 0 ≤ A D C σ
  upper : ∀ {D C}, C ⊆ D → ∀ σ, A D C σ ≤ 2
  wall : ∀ {D C}, C ⊆ D → DependsOn (A D C) (↑(neighborhood D \ D) : Set Site)
  compare : ∀ {D S C}, S ⊆ D → ∀ σ, A D C σ ≤
    ∫ τ, A S C τ ∂(updateLaw b D σ).toMeasure
  translate : ∀ x D C σ, A (move x D) (move x C) σ = A D C (shift x σ)

def row (A : Cost) (r n t : ℕ) (i : ↥(box n)) : Ω → ℝ :=
  A (box (2*t)) (move i.val (box r))

def total (A : Cost) (r n t : ℕ) (σ : Ω) :=
  ∑ i : ↥(box n), row A r n t i σ

theorem centered (r : ℕ) : move 0 (box r) = box r := by
  ext x
  simpa only [zero_add] using mem_move (Λ := box r) (0 : Site) x

def view (A : Cost) (r R n : ℕ) (o x : Site) (σ : Ω) :=
  if n ≤ R then A (move o (box (2*n))) (move x (box r)) σ else 0

def First (b : Length.Band) (A : Cost) (s : ℕ → ℝ) (K : ℝ) (r R : ℕ) : Prop :=
  ∀ {n : ℕ} {o x : Site}, 2*r ≤ n → n ≤ R → x ∈ move o (box n) →
    (∫ σ, A (move o (box (2*n))) (move x (box r)) σ ∂(Spatial.reference b n o).toMeasure) ≤
      K * s n / s r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
