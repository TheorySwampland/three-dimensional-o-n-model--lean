module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Window
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Construction of the two heat probes from a single realizing sequence.
The hypothesis on the retained bonds concerns their separated limit at
each fixed dose. The integrated estimate is a conclusion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter MeasureTheory Set StatisticalMechanics.PhaseDiagram XY
open scoped Topology

/-- The polynomial denominator is needed only at the measured radius.
The unnormalized derivative has a constant fixed-order bound. -/
theorem Probe.normalize {n : ℕ} {b c D M S : ℝ} {f : ℝ → ℝ} (h : Probe n D f)
    (hc : 0 < c) (hS : 0 < S) (hb : c * S ^ (-M) ≤ b) :
    Probe n (D/c * S ^ M) (fun x => f x / b) := by
  have hp : 0 < b := (mul_pos hc (Real.rpow_pos_of_pos hS _)).trans_le hb
  have hD := (norm_nonneg _).trans (h.bound 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨h.smooth.div_const _, fun x hx => ?_⟩
  simp only [div_eq_mul_inv, iteratedDerivWithin_mul_const_field, norm_mul,
    norm_inv, Real.norm_of_nonneg hp.le]
  have hle : b⁻¹ ≤ (c * S ^ (-M))⁻¹ := inv_anti₀ (by positivity) hb
  rw [Real.rpow_neg hS.le, mul_inv, inv_inv] at hle
  rw [mul_assoc]
  exact mul_le_mul (h.bound x hx) hle (by positivity) hD

namespace DoseLimit

variable {β t : ℝ} {T A : ℕ → ℝ} {p : ℕ → Charge Site} {C : ℝ → ℝ}
  {X : Type*} [MeasurableSpace X] {μ : Measure X} {Ω : ℕ → Set X} {ρ : ℝ → X → ℝ}

/-- The finite subsets of bonds depend on the retained region and the
lattice row, but cannot move during the dose integral. -/
theorem region (h : DoseLimit β t T A p C)
    (hcover : AECover μ atTop Ω) (hn : ∀ᵐ z ∂μ, 0 ≤ ρ 0 z)
    (hi : ∀ k, IntegrableOn (ρ 0) (Ω k) μ)
    (hc : ∀ k, Continuous (fun u => ∫ z in Ω k, ρ u z ∂μ))
    (hm : ∀ k, ∃ B, MarkLimit β t T A p B (fun u => ∫ z in Ω k, ρ u z ∂μ)) :
    Region μ Ω ρ C := by
  refine ⟨hcover, hn, hi, hc, fun k => ?_⟩
  obtain ⟨B, hb⟩ := hm k
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact h.loss hb (hc k) (show 0 < u from hu).le

/-- At one separated point, the free-row limits, dilation law and
fixed-order controls imply the pair of normalized probes used by He3. -/
theorem probes [TopologicalSpace X] {W : ℝ → X → ℝ} {z : X} {f : ℝ → ℝ}
    {n : ℕ} {a y K S M : ℝ} (h : DoseLimit β t T A p C)
    (ht : 0 < t) (hy : 0 < y) (ha : 0 ≤ a) (hunit : C 0 = 1)
    (hchange : ∀ x ∈ Icc (0 : ℝ) 1, (1+x)^a * f x = C (increment t y x))
    (hcover : AECover μ atTop Ω) (hn : ∀ᵐ w ∂μ, 0 ≤ ρ 0 w)
    (hi : ∀ k, IntegrableOn (ρ 0) (Ω k) μ)
    (hc : ∀ k, Continuous (fun u => ∫ w in Ω k, ρ u w ∂μ))
    (hm : ∀ k, ∃ B, MarkLimit β t T A p B (fun u => ∫ w in Ω k, ρ u w ∂μ))
    (hw : Window μ W z K S) (hz : ContinuousAt (ρ 0) z) (hK : (3*t*y)⁻¹ ≤ K)
    (hf : Probe n (K * S ^ M) f) (hg : Probe n (K * S ^ M) (localProbe μ W (ρ 0))) :
    ∃ I f g, OneSided n K M S I f g ∧ ρ 0 z = reading g :=
  ⟨_, _, _, (h.region hcover hn hi hc hm).oneSided
    (h.uniform ht hy ha hunit hchange) hw hz hK hf hg⟩

end DoseLimit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
