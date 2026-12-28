module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Secant
import Mathlib.Tactic.Positivity

/-! Match the aperture in the two-label test to the one used in both
the fixed-angle differential estimate and the moving-angle comparison. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K O : Set X} {S : ℝ → X → X}
  {m δ : X → ℝ} {V : ℕ → ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ}
  {b : ℝ → ℝ} {z c C A γ t₀ κ g : ℝ}
  {E : Peak.Correction Y (fixed K S) O m b t₀}

/-- The power bound is applied after sending the time to infinity for
each fixed arm. The required late thresholds are produced by the
secant estimate and need not be uniform in arm length. -/
theorem PairLimit.global_of_secant {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → ℝ} {R : ℝ}
    (h : PairLimit Y K S m V) (ha : LabelAverage V (Window.table F z) ρ x y R)
    (hc : Trajectory Y K) (hi : Increment K S m δ)
    (hs : Window.Secant F G z c C) (hv : 0 < c) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hl : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsBoundedUnder (· ≥ ·) atTop (G v) ∧
      -(A * v ^ γ) ≤ liminf (G v) atTop)
    (hf : equality K S δ ⊆ fixed K S) (hO : ∀ P ∈ fixed K S, O ∈ 𝓝 P)
    (he : Peak.Step E κ g) : Global K S m b t₀ := by
  obtain ⟨T, hangle⟩ := hs.angle hA hl
  have hr := lt_min hγ (half_pos zero_lt_one)
  obtain ⟨ht, hd⟩ := hangle.compare (Window.summable_lossRate _ hr)
    (D := 16 / c) (by positivity) (div_mul_cancel₀ _ hv.ne').ge
  exact (h.angular hi ha).global_of_step hc hi ht hr hd hf hO he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
