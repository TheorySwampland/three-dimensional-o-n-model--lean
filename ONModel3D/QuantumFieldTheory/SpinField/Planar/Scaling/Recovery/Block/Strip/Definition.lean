module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Definition

/-! Loss of information after removing a thin boundary layer of a
rectangular record. The outside observation may be stopped anywhere
beyond the prescribed collar. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block

open MeasureTheory Filter
open Stress.Fixed.Construction.Displacement.Report.Layer (rect cmi)

def inflate (e : Site × Site) (k : ℕ) : Site × Site :=
  (fun i => e.1 i - k, fun i => e.2 i + k)

def erode (e : Site × Site) (k : ℕ) : Site × Site :=
  (fun i => e.1 i + k, fun i => e.2 i - k)

def Size (e : Site × Site) (n M : ℕ) : Prop :=
  ∀ i, 100*(n:ℤ) ≤ e.2 i - e.1 i + 1 ∧ e.2 i - e.1 i + 1 ≤ (M:ℤ)*n

def Increment (ν : ProbabilityMeasure (SpinConfiguration 2)) (M : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → m*k ≤ n →
    ∀ e : Site × Site, Size e n M → ∀ B : Finset Site,
    (Disjoint B (rect (inflate e (12*n))) →
      cmi ν ∅ B (rect (inflate e k)) ≤ cmi ν ∅ B (rect e) + C/m) ∧
    (B ⊆ rect (erode e (12*n)) → ∀ Ω : Finset Site, rect (inflate e (12*n)) ⊆ Ω →
      cmi ν ∅ B (Ω \ rect e) ≤ cmi ν ∅ B (Ω \ rect (inflate e k)) + C/m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block
