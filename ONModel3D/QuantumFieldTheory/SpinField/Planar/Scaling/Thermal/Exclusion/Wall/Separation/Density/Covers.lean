module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.ByRectangles

/-! Put the finite magnetic rows on a cover of the trimmed shell.
The unweighted and weighted angular tests have already been coupled
before drawing the rows. -/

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

variable {O : Set (Point 2)} {q : ℕ} {K : ℕ → Finset Site}


def Covers (h : Realizes ν S p u Q) (q : ℕ) (O : Set (Point 2)) : Prop :=
  ∀ L : ℕ, 32 ≤ L → ∃ α : Type, Finite α ∧
    ∃ (V : α → Set (Point 2)) (A : α → ℕ → Set Site) (I : α → ℕ → Finset Site),
      (∀ i, V i ⊆ O) ∧ Rectangles h V A I ∧
      ∀ᶠ m in atTop,
        let n := u m / q
        (∀ x ∈ Shell.surface n, Shell.Clear n (n/L) x → x ∈ ⋃ i, A i m) ∧
        ∀ i, Shell.Far n (I i m)

theorem Covers.angular (hc : Covers h q O) (hq : 0 < q) (hj : Tendsto j l atTop)
    (hk : ∀ᶠ w in l, box (4*(u (j w)/q)-1) ⊆ K (j w)) (hC : 1 ≤ C)
    (hz : ∀ᶠ w in l, IsBoundedObservable (Z w) ∧ (∀ σ, 0 ≤ Z w σ))
    (hs : ∀ᶠ w in l, DependsOn (Z w) (box (2*(u (j w)/q)-1) : Set Site))
    (hp : ∀ᶠ w in l, Shell.Paid (u (j w)/q) (Z w) C) :
    ByRectangles h l j O Z (fun w => (rim (K (j w)) : Set Site)) := by
  intro ε he
  obtain ⟨L,hL,ha⟩ := Shell.budget C hC he
  obtain ⟨α,hα,V,A,I,hv,g,ht⟩ := hc L hL
  have hn : Tendsto (fun w => u (j w)/q) l atTop :=
    (Nat.tendsto_div_const_atTop hq.ne').comp (h.strict.tendsto_atTop.comp hj)
  refine ⟨α,hα,V,A,I,C,hv,g,⟨hC,hz,?_,?_⟩,?_⟩
  · filter_upwards [hp,hj.eventually ht] with w hw h₁ i
    exact (hw _ (h₁.2 i)).1
  · filter_upwards [hp,hj.eventually ht] with w hw h₁ i
    exact (hw _ (h₁.2 i)).2
  filter_upwards [hn.eventually ha,hj.eventually ht,hk,hz,hs,hp] with w hw h₁ h₂ h₃ h₄ h₅
  exact hw _ _ _ h₂ h₁.1 h₃.1 h₃.2 h₄ h₅

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
