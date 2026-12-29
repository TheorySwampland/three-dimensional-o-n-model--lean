module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.MovingCell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Patches

/-! For a finite family of disjoint observations, a common row length
can be fixed before the lattice limit. Each rim may have its own
positive separation from the rectangular observation. -/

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

structure Rectangles (h : Realizes ν S p u Q)
    (V : α → Set (Point 2)) (A : α → ℕ → Set Site) (I : α → ℕ → Finset Site) : Prop where
  moving : ∀ i, Moving (V i) (Window.mesh h) (A i)
  apart : ∀ᶠ n in atTop, Separated (fun i => I i n) (fun i => A i n)
  gap : ∀ i, ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ A i n, ∀ y ∈ rim (I i n),
    δ ≤ (Window.mesh h n).val * ‖x-y‖

structure Away (l : Filter ι) (j : ι → ℕ) (I : α → ℕ → Finset Site)
    (Z : ι → Reading) (C : ℝ) : Prop where
  one : 1 ≤ C
  valid : ∀ᶠ w in l, IsBoundedObservable (Z w) ∧ (∀ σ, 0 ≤ Z w σ)
  source : ∀ᶠ w in l, ∀ i, DependsOn (Z w) (I i (j w) : Set Site)ᶜ
  price : ∀ᶠ w in l, ∀ i, PatchBound (Z w) (rim (I i (j w))) C

variable [Fintype α]

theorem Rectangles.record (g : Rectangles h V A I)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hb : ∀ i, Generates (V i) Q (b i)) (hz : Away l j I Z C) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ w in l,
      ∀ X : Reading, Valid X → DependsOn X (⋃ i, A i (j w)) →
      ∃ f : (α → Row k) → ℝ, (∀ r, f r ∈ Set.Icc (0:ℝ) 1) ∧
        Change (Z w) X (fun σ => f (fun i => row h (b i) k (j w) σ))
          (Fintype.card α * Real.sqrt (C * (2*ε))) := by
  have hu (i : α) : ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      DependsOn (row h (b i) k n) (A i n) ∧
      LocalStep (I i n) (A i n ∪ rim (I i n)) (refreshCell (A i n) (row h (b i) k n)) ε := by
    obtain ⟨δ,hδ,hs⟩ := g.gap i
    exact moving_cell h hQ hν hS (g.moving i) (hb i)
      (g.apart.mono fun _ hn => hn.contains i) hδ hs he
  filter_upwards [eventually_all.mpr hu] with k hk
  filter_upwards [hj.eventually g.apart,hj.eventually (eventually_all.mpr hk),
    hz.valid,hz.source,hz.price] with w hw h₁ h₂ h₃ h₄ X hx hs
  exact hw.record (fun i => (h₁ i).1) (fun i => (h₁ i).2) h₂.1 h₂.2 h₃ hz.one h₄ hx hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
