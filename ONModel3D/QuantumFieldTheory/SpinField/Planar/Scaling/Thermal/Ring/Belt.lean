module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Belt

/-! Construct the ring data for the actual annular perturbation. The
sample space may retain the auxiliary bond colours of the cut argument.
Only its spin marginal enters the comparison of the two magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Exclusion
open NonGaussian.Threshold (betaChi_pos)
open scoped ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {s : Ω → SpinConfiguration 2}
  {P : ProbabilityMeasure Ω} {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {B K : ℕ} {p C A : ℝ}

theorem pairing_map (hs : Measurable s) (h : P.toMeasure.map s = μ.toMeasure)
    (t : ℝ) (n : ℕ) : pairing s P t n = pairing id μ t n := by
  have hc : Continuous fun σ => magnetic t n σ ^ 4 * conj (magnetic 1 n σ ^ 4) :=
    ((continuous_magnetic t n).pow 4).mul
      (Complex.continuous_conj.comp ((continuous_magnetic 1 n).pow 4))
  simp only [pairing, id_eq, ← h, integral_map hs.aemeasurable hc.aestronglyMeasurable]

theorem eighth_map (hs : Measurable s) (h : P.toMeasure.map s = μ.toMeasure)
    (t : ℝ) (n : ℕ) : eighth s P t n = eighth id μ t n := by
  have hc : Continuous fun σ => ‖magnetic t n σ‖ ^ 8 := (continuous_magnetic t n).norm.pow 8
  simp only [eighth, id_eq, ← h, integral_map hs.aemeasurable hc.aestronglyMeasurable]

/-- The remaining wired estimate of `temperature/belt.md` (1), with
the homogeneous axial mass at precisely the temperature of the band. -/
def Transfer (K : ℕ) (A : ℝ) : Prop :=
  ∀ R, 1 ≤ R → ∀ b ∈ Set.Icc (betaChi / 2) betaChi,
    wired K R b 1 ≤ A * patches K * Real.exp (-((K : ℝ) - 21) * R * m b)

/-- The magnetic growth input fixes the eighth-moment constant before
choosing either the dose or the window. A coloured extension of the same
spin law can be used for the subsequent wall argument. -/
def belt (hB : 8 < B) (hK : 256 ≤ K) (hp : 0 < p)
    (hreg : ∀ r, Charge.Regular (boxSum (XY.freeState betaChi)) p C r)
    (hA : 0 < A) (htransfer : Transfer K A)
    (hs : Measurable s) (law : ℕ → ℝ → ProbabilityMeasure Ω)
    (hlaw : ∀ n, ∀ b ∈ Set.Icc (betaChi / 2) betaChi,
      (law n b).toMeasure.map s = (state K (radius B K n) b).toMeasure) :
    Belt Ω B K where
  spin := s
  measurable := hs
  law := law
  first R b := wired K R b 1
  fourth R b := wired K R b 4
  M := (uniform_eighth hp hreg).choose
  A := A
  collar := hB
  size := hK
  moment_pos := (uniform_eighth hp hreg).choose_spec.1
  transfer_pos := hA
  mono n hn b hb b' hb' hle := by
    dsimp only
    rw [pairing_map hs (hlaw n b hb), pairing_map hs (hlaw n b' hb')]
    have hn' := hn.outer_steps
    exact pairing_mono K _ (inner_pos hB hK) (by omega : 0 < n)
      ((half_pos betaChi_pos).le.trans hb.1) ((half_pos betaChi_pos).le.trans hb'.1) hle
  moment n b hb t ht hn := by
    rw [eighth_map hs (hlaw n b hb)]
    exact (uniform_eighth hp hreg).choose_spec.2 K _ b
      ⟨(half_pos betaChi_pos).le.trans hb.1, hb.2⟩ t n ht hn
  harmonic R _ b hb := wired_bound K R ((half_pos betaChi_pos).le.trans hb.1)
  compare n hr hx hy b hb := by
    rw [pairing_map hs (hlaw n b hb), eighth_map hs (hlaw n b hb), eighth_map hs (hlaw n b hb)]
    exact compare (by omega : 2 ≤ K) hr ((half_pos betaChi_pos).le.trans hb.1) hx hy
  transfer := htransfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice
