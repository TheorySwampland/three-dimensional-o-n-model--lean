module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.FiniteSquare

/-! Reduction to separated rectangular patches is sufficient for
domination on the original angular observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology
open Recovery.Block
open Recovery.Cell (information read Row)
open Recovery.Block.Unit (Moving)


open Stress.Fixed (IsBoundedObservable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {α ι : Type} {l : Filter ι} {j : ι → ℕ}
    {V : α → Set (Point 2)} {A : α → ℕ → Set Site} {I : α → ℕ → Finset Site}
    {b : α → ℕ → Recovery.Cut} {Z : ι → Reading} {C δ ε : ℝ}

variable {O : Set (Point 2)} {D : ι → Set Site}

/-- A common approximation by angular observations on separated
rectangles lying in the permitted exterior region. -/
def ByRectangles (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (O : Set (Point 2)) (Z : ι → Reading) (D : ι → Set Site) : Prop :=
  ∀ ε > (0:ℝ), ∃ α : Type, Finite α ∧
    ∃ (V : α → Set (Point 2)) (A : α → ℕ → Set Site) (I : α → ℕ → Finset Site) (C : ℝ),
      (∀ i, V i ⊆ O) ∧ Rectangles h V A I ∧ Away l j I Z C ∧
      ∀ᶠ w in l, ∀ X : Reading, Valid X → DependsOn X (D w) →
        ∃ Y : Reading, Change (Z w) X Y ε ∧ DependsOn Y (⋃ i, A i (j w))

theorem ByRectangles.dominates (ha : ByRectangles h l j O Z D)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hc : 0 < C) (hf : FiniteSquare h l j O Z C) :
    Dominates l D (fun _ => vacuum) (fun w => Retreat.tilt (Z w)) := by
  classical
  intro ε hε
  obtain ⟨δ,hδ,η,hη,hr⟩ := event_transfer hc (half_pos hε)
  let d := min (δ/4) (ε/4)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨α,hα,V,A,I,M,hv,g,hz,hp⟩ := ha d hd
  let : Fintype α := Fintype.ofFinite α
  choose b hb using fun i => Recovery.Block.generates (V i) Q
  obtain ⟨r,h₁,h₂⟩ := target (Fintype.card α) M hd
  obtain ⟨k,hk⟩ := (g.record hQ hν hS hj hb hz h₁).exists
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [hz.valid,hp,hk,hf.events hv hb k hη] with w hw hw' h₃ h₄ X hx hs hx'
  obtain ⟨Y,hy,hy'⟩ := hw' X hx hs
  obtain ⟨f,_,h₅⟩ := h₃ Y hy.valid hy'
  have h₆ := hy.trans (h₅.mono h₂)
  let u := grid h b k (j w)
  have h₇ : (∫ σ, f (u σ) ∂vacuum) < δ := by
    have h₈ : -(d+d) ≤ (∫ σ, X σ ∂vacuum) - ∫ σ, f (u σ) ∂vacuum :=
      (abs_le.mp h₆.empty).1
    have h₉ : d ≤ δ/4 := min_le_left ..
    linarith only [h₈,h₉,hx']
  have h₈ := hr u (Z w) f (hw.1.integrable (StatisticalMechanics.PhaseDiagram.XY.freeState betaChi))
    hw.2 h₄ h₆.valid h₇
  have h₉ : (∫ σ, Z w σ * X σ ∂vacuum) - (∫ σ, Z w σ * f (u σ) ∂vacuum) ≤ d+d :=
    (abs_le.mp h₆.full).2
  have h₀ : d ≤ ε/4 := min_le_right ..
  rw [tilted hw.1.1 hw.2]
  linarith only [h₀,h₈,h₉]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
