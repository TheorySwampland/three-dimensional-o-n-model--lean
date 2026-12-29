module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Rectangles
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.FiniteEvent

/-! The exterior estimate needs only fixed events of fixed finite
magnetic records. All constants used here are independent of the
number and width of the individual windows. -/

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

variable {O : Set (Point 2)}

def grid (h : Realizes ν S p u Q) (b : α → ℕ → Recovery.Cut) (k n : ℕ) (σ : Spin) :=
  fun i => row h (b i) k n σ

/-- A common squared norm bound on the limiting probabilities of
fixed exterior magnetic events. -/
def FiniteSquare (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (O : Set (Point 2)) (Z : ι → Reading) (C : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] (V : α → Set (Point 2)) (b : α → ℕ → Recovery.Cut),
    (∀ i, V i ⊆ O) → (∀ i, Generates (V i) Q (b i)) →
    ∀ k : ℕ, ∀ E : Set (α → Row k), ∀ η > (0:ℝ), ∀ᶠ w in l,
      (∫ σ, Z w σ * event (grid h b k (j w)) E σ ∂vacuum)^2 ≤
        C * (∫ σ, event (grid h b k (j w)) E σ ∂vacuum) + η

theorem FiniteSquare.events [Fintype α] (hf : FiniteSquare h l j O Z C)
    (hv : ∀ i, V i ⊆ O) (hb : ∀ i, Generates (V i) Q (b i))
    (k : ℕ) (he : 0 < ε) :
    ∀ᶠ w in l, EventBound (grid h b k (j w)) (Z w) C ε := by
  classical
  exact eventually_all.mpr fun E => hf V b hv hb k E ε he

theorem target (m : ℕ) (C : ℝ) (he : 0 < ε) :
    ∃ δ > (0:ℝ), m * Real.sqrt (C * (2*δ)) ≤ ε := by
  have h₁ : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₂ := ((h₁.const_mul 2).const_mul C).sqrt.const_mul (m:ℝ)
  rw [mul_zero,mul_zero,Real.sqrt_zero,mul_zero] at h₂
  obtain ⟨d,hg,hd⟩ := ((h₂.eventually_lt_const he).and self_mem_nhdsWithin).exists
  exact ⟨d,hd,hg.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
