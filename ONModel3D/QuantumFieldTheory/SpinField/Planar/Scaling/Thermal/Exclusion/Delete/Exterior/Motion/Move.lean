module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Variation

/-! Move one physical exterior label, at a fixed magnetic accumulation
point. Only the initial norm, the lattice samples and the first Ward
derivative enter each scalar test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Mixing (borel Priced Tested)
open Detection.Positive.Cross (Frame)
open Stress.Fixed.Gap.Compact (ProductControl)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ν : Measure E}
    {ι : Type*} {l : Filter ι} {P : Fiber} [CompleteSpace P.E]
    {r p : ι → ℕ} {C : Frame P l} {T : P.E →L[ℝ] P.E}
    {η : Type*} [Fintype η] {c δ M L : ℝ}

def Moves (η : Type*) [Fintype η] (ν : Measure E) (C : Frame P l)
    (T : P.E →L[ℝ] P.E) (r p : ι → ℕ) (c δ M : ℝ) : Prop :=
  ∃ Z : Set P.E, Dense Z ∧ ∀ X : ι → Observable, ∀ U > (0:ℝ), Priced l r X U →
    ∀ z ∈ Z, ∃ G : List (E × η) → ℝ → ℝ,
      Variation l ν X r c δ M ‖adjoint T z‖ G ∧
        Tendsto (fun i => ⟪borel (p i) (X i),C.lift i z⟫_ℝ) l (𝓝 (G [] 1))

theorem Moves.tested {A B D : ℝ} {K : ℕ} (h : Moves η ν C T r p c δ M)
    (hA : ProductControl (XY.freeState betaChi) A) (ha : 0 < A)
    (hD : WallCost D) (hd : 0 < D)
    (hg : Packing.Geometry ν c B K) (hm : 0 ≤ M) (hδ : 0 ≤ δ)
    (hs : δ * (max A D * M) * Packing.rate c B K ≤ 1/2) :
    Tested C T r p (2*D^2) := by
  obtain ⟨Z,hZ,h⟩ := h
  refine ⟨Z,hZ,fun X U hu hx z hz ε he => ?_⟩
  obtain ⟨G,hv,ht⟩ := h X U hu hx z hz
  have hb := hv.estimate hA ha hD hd hu.le hm (norm_nonneg _) hx hg hδ hs
  apply ht.abs.eventually_le_const
  rw [← mul_assoc,← mul_assoc] at hb
  exact lt_of_le_of_lt hb (lt_add_of_pos_right _ he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
