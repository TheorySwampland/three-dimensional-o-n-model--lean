module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition

/-!
# Reflection across a time slice

The negative half-space accepts arbitrary spectators. The positive
half-space contains magnetic and stress insertions. Reflection of a
stress component supplies its tensor character.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
namespace Tower.Charge.Magnetic.Mirror

structure Word (ι : Type) (ρ : ℝ) where
  length : ℕ
  label : Fin length → ι
  point : Config 2 length
  distinct : Function.Injective point
  below : ∀ i, point i 0 < ρ

variable {ι κ : Type} {ρ : ℝ}

def Word.map (f : ι → κ) (w : Word ι ρ) : Word κ ρ :=
  ⟨w.length, f ∘ w.label, w.point, w.distinct, w.below⟩

structure Positive (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) (ρ : ℝ) where
  length : ℕ
  label : Fin length → ι
  point : Config 2 length
  distinct : Function.Injective point
  above : ∀ i, ρ < point i 0
  known : ∀ i, label i ∈ Set.range σ ∨ label i ∈ Set.range τ

def reflect (ρ : ℝ) (x : Point 2) : Point 2 :=
  Function.update x 0 (2 * ρ - x 0)

@[simp] theorem reflect_zero (ρ : ℝ) (x : Point 2) : reflect ρ x 0 = 2 * ρ - x 0 := by
  simp [reflect]

theorem reflect_involutive (ρ : ℝ) : Function.Involutive (reflect ρ) := by
  intro x
  funext i
  by_cases hi : i = 0
  · subst i
    simp
  simp [reflect, hi]

def tensorSign (s : Fin 3 × Fin 3) : ℝ :=
  (if s.1 = 0 then -1 else 1) * (if s.2 = 0 then -1 else 1)

def parity (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) (a : ι) : ℝ := by
  classical
  exact if a ∈ Set.range σ then 1 else
    if h : a ∈ Set.range τ then tensorSign h.choose else 1

variable {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}

def Positive.mirror (p : Positive σ τ ρ) : Word ι ρ :=
  ⟨p.length, p.label, reflect ρ ∘ p.point,
    (reflect_involutive ρ).injective.comp p.distinct,
    fun i => by simp only [Function.comp_apply, reflect_zero]; linarith [p.above i]⟩

def Positive.sign (p : Positive σ τ ρ) : ℝ :=
  ∏ i, parity σ τ (p.label i)

def B (H : PointSource.Collection ι) (p : Positive σ τ ρ) (w : Word ι ρ) : ℝ :=
  H (p.length + w.length) (Fin.append p.label w.label) (Fin.append p.point w.point)

def gram (H : PointSource.Collection ι) (p q : Positive σ τ ρ) : ℝ :=
  q.sign * B H p q.mirror

variable {N : ℕ}

def error (H : PointSource.Collection ι) (w : Word ι ρ)
    (c : Fin N → ℝ) (u : Fin N → Word (Fin 2) ρ) (p : Positive σ τ ρ) : ℝ :=
  B H p w - ∑ i, c i * B H p ((u i).map σ)

structure Approx (H : PointSource.Collection ι) (w : Word ι ρ) (ε : ℝ)
    (c : Fin N → ℝ) (u : Fin N → Word (Fin 2) ρ)
    (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) : Prop where
  one : ∀ p : Positive σ τ ρ,
    error H w c u p ^ 2 ≤ ε ^ 2 * gram H p p
  sub : ∀ p q : Positive σ τ ρ,
    (error H w c u p - error H w c u q) ^ 2 ≤
      ε ^ 2 * (gram H p p - gram H p q - gram H q p + gram H q q)

end Tower.Charge.Magnetic.Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
