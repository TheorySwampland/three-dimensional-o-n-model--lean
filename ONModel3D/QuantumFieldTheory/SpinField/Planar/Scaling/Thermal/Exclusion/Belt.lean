module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Endpoint

/-! The lattice inputs for `temperature/window.md` (1)–(2). The unwired
law is indexed by lattice length and the inverse temperature in the ring.
The wired readings use the rounded ring radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open MeasureTheory
open NonGaussian (betaChi)
open Thermal.Ring (Fits inner radius patches)

/-- Comparison data for a single collar and a single ring width.
The estimate for the two fourth powers is required only after both
site sets have been placed on their respective sides of the ring. -/
structure Belt (Ω : Type*) [MeasurableSpace Ω] (B K : ℕ) where
  spin : Ω → SpinConfiguration 2
  measurable : Measurable spin
  law : ℕ → ℝ → ProbabilityMeasure Ω
  first : ℕ → ℝ → ℝ
  fourth : ℕ → ℝ → ℝ
  M : ℝ
  A : ℝ
  collar : 8 < B
  size : 256 ≤ K
  moment_pos : 0 < M
  transfer_pos : 0 < A
  mono : ∀ n, Fits B K n →
    MonotoneOn (fun b => pairing spin (law n b) (inner B K) n) (Set.Icc (betaChi / 2) betaChi)
  moment : ∀ n : ℕ, ∀ b ∈ Set.Icc (betaChi / 2) betaChi, ∀ t : ℝ, 0 < t →
    2 ≤ ⌊t * (n : ℝ)⌋₊ → eighth spin (law n b) t n ≤ M
  harmonic : ∀ R, 1 ≤ R → ∀ b ∈ Set.Icc (betaChi / 2) betaChi,
    first R b ∈ Set.Icc 0 1 ∧ fourth R b ∈ Set.Icc 0 (first R b ^ 4)
  compare : ∀ n, 1 ≤ radius B K n →
    (∀ x ∈ sites (inner B K) n, ‖x‖ < radius B K n) →
    (∀ x ∈ sites 1 n, (K : ℝ) * radius B K n < ‖x‖) →
    ∀ b ∈ Set.Icc (betaChi / 2) betaChi,
      |pairing spin (law n b) (inner B K) n| ≤ fourth (radius B K n) b *
        Real.sqrt (eighth spin (law n b) (inner B K) n) * Real.sqrt (eighth spin (law n b) 1 n)
  transfer : ∀ R, 1 ≤ R → ∀ b ∈ Set.Icc (betaChi / 2) betaChi,
    first R b ≤ A * patches K * Real.exp (-((K : ℝ) - 21) * R * m b)

variable {Ω : Type*} [MeasurableSpace Ω] {B K : ℕ}

/-- Build the window with the homogeneous infinite-volume mass, keeping
the two endpoint norms in the original graph. -/
def Belt.window (v : Belt Ω B K) : Ring.Window betaChi m B K v.M v.A where
  pair n b := pairing v.spin (v.law n b) (inner B K) n
  first := v.first
  fourth := v.fourth
  collar := v.collar
  size := v.size
  moment_pos := v.moment_pos
  transfer_pos := v.transfer_pos
  mono := v.mono
  wire n hn b hb := by
    obtain ⟨hi, ho⟩ := separated hn
    obtain ⟨h₁, h₄⟩ := v.harmonic _ hn.radius_pos _ hb
    exact ⟨h₁, h₄, _, _, v.moment n b hb _ (Ring.inner_pos v.collar v.size) hn.inner_steps,
      v.moment n b hb _ zero_lt_one (by simpa using hn.outer_steps),
      v.compare n hn.radius_pos hi ho b hb⟩
  transfer := v.transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
