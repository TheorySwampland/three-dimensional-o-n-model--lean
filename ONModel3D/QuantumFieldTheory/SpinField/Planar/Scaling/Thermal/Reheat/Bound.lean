module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.SignedWindow
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Extraction
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! Uniform control of signed second moments and higher even moments
under changes of box units in a sequence of moving spin laws. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

/-- A lower bound on every signed window, in terms of its Fourier mass. -/
structure Lower (P : FieldLaw 2) (D : ℝ) : Prop where
  pos : 0 < D
  centered : ∀ f : SpinTest 2, (∫ ω, ω f ∂P.toMeasure) = 0
  lower : ∀ (i : Fin (2 : ℕ+)) (f : RealTest) (R : ℝ), 0 < R →
    windowMass R (windowTransform f) ≤ fejerConstant * 36 * (1 + R ^ 2) * (2 : ℝ) *
      (D * ∫ ω, (ω (componentTest i f)) ^ 2 ∂P.toMeasure)

/-- The same constant may be used for every radius of the zoom orbit. -/
structure Upper (P : FieldLaw 2) (D : ℝ) : Prop where
  pos : 0 < D
  even : ∀ (i : Fin (2 : ℕ+)) (n : ℕ) (f : RealTest),
    Integrable (fun ω : Field 2 => (ω (componentTest i f)) ^ (2*n)) P.toMeasure ∧
    (∫ ω, (ω (componentTest i f)) ^ (2*n) ∂P.toMeasure) ≤
      D ^ n * (2 * (4 * Real.exp 1 * n) ^ n * (envelopeConstant * testSize f) ^ (2*n))

variable {S : LatticeFamily} {ρ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}
    {z : ℕ → Spacing → Spacing} {a : ℕ → Spacing} {P : FieldLaw 2} {D : ℝ}

theorem Lower.nondegenerate (hl : Lower P D) : IsNondegenerate P := by
  refine ⟨hl.centered, fun i f hf => ?_⟩
  obtain ⟨R, hR, hpos⟩ := exists_windowMass_pos hf
  have := fejerConstant_pos
  exact pos_of_mul_pos_right
    (pos_of_mul_pos_right (hpos.trans_le (hl.lower i f R hR)) (by positivity)) hl.pos.le

private theorem power_compare (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : Spacing)
    (v w : Spacing → Spacing) (h : (v b).val ^ 2 ≤ D * (w b).val ^ 2)
    (n : ℕ) (f : SpinTest 2) :
    (∫ σ, (((v b).val • S b σ) f) ^ (2*n) ∂ν.toMeasure) ≤
      D ^ n * ∫ σ, (((w b).val • S b σ) f) ^ (2*n) ∂ν.toMeasure := by
  simp only [smul_apply, smul_eq_mul, mul_pow, integral_const_mul, ← mul_assoc]
  have hn : 0 ≤ ∫ σ, (S b σ f) ^ (2*n) ∂ν.toMeasure :=
    integral_nonneg fun _ => Even.pow_nonneg (even_two_mul n) _
  refine mul_le_mul_of_nonneg_right ?_ hn
  rw [pow_mul, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) h n

private theorem power_limit (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law (ρ j) S (z j) (a j)) P)
    (n : ℕ) (f : SpinTest 2) :
    Tendsto (fun j => ∫ σ, (((z j (a j)).val • S (a j) σ) f) ^ n ∂(ρ j).toMeasure)
      atTop (𝓝 (∫ ω, (ω f) ^ n ∂P.toMeasure)) := by
  have he (j : ℕ) := (lattice_scaled hS (z j)).power_integral (ρ j) (a j) f n
  have ht := (hl.2 n (fun _ => f)).2.2
  simp only [mixedMoment, Fin.prod_const] at ht
  exact ht.congr he

theorem lower_of_box (hS : IsRawField S) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => law (ρ j) S (z j) (a j)) P) (hD : 0 < D)
    (hb : ∀ᶠ j in atTop, ∃ h : Mesh.Input (ρ j),
      (varianceUnit _ h.positive.twoPoint_nonneg (a j)).val ^ 2 ≤ D * (z j (a j)).val ^ 2) :
    Lower P D := by
  refine ⟨hD, fun f => ?_, fun i f R hR => ?_⟩
  · have ht := (hl.2 1 (fun _ => f)).2.2
    simp only [mixedMoment, Fin.prod_univ_one] at ht
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [hb] with j hj
    obtain ⟨h, _⟩ := hj
    have hz : magnetization (ρ j) = 0 :=
      magnetization_eq_zero_of_neg (Subtype.ext (h.symmetric (LinearIsometryEquiv.neg ℝ)).map_eq)
    exact ((lattice_scaled hS (z j)).integral_zero h.reflected.stationary hz (a j) f).symm
  have hC : 0 < fejerConstant * 36 := mul_pos fejerConstant_pos (by norm_num)
  have ht := (power_limit hS hl 2 (componentTest i f)).const_mul D
  have hs : Tendsto (fun j => (a j).val * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using (show Tendsto (fun j => (a j).val) atTop (𝓝 0) from ha).mul_const R
  refine windowMass_le_of_tendsto (continuous_windowTransform f)
    (fun j => continuous_sampledTransform (a j) f) (tendsto_sampledTransform ha f)
    (mul_nonneg (by positivity) (mul_nonneg hD.le (integral_nonneg fun _ => sq_nonneg _)))
    (ht.const_mul _) ?_
  filter_upwards [hb, Tendsto.eventually_le_const zero_lt_one ha,
    hs.eventually_le_const (by norm_num : (0:ℝ) < 1/3)] with j hj h₁ h₂
  obtain ⟨h, hu⟩ := hj
  let v := varianceUnit _ h.positive.twoPoint_nonneg
  have hw := Mesh.sampled_bound h.reflected.stationary h.symmetric
    (lowFrequency_of_reflection h.reflected h.symmetric h.positive.twoPoint_nonneg)
    hC (lattice_scaled hS v) h₁ hR h₂ i f
  have hc := power_compare (S := S) (ρ j) (a j) v (z j) hu 1 (componentTest i f)
  norm_num only [pow_one, Nat.mul_one, show ((2:ℕ+) : ℝ) = 2 by norm_num] at hc hw
  exact hw.trans (mul_le_mul_of_nonneg_left hc (by positivity))

theorem upper_of_box (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law (ρ j) S (z j) (a j)) P) (hD : 0 < D)
    (hb : ∀ᶠ j in atTop, ∃ h : Mesh.Input (ρ j),
      (z j (a j)).val ^ 2 ≤ D * (varianceUnit _ h.positive.twoPoint_nonneg (a j)).val ^ 2) :
    Upper P D := by
  refine ⟨hD, fun i n f => ⟨?_, ?_⟩⟩
  · simpa only [Fin.prod_const] using
      (hl.2 (2*n) (fun _ => componentTest i f)).1
  refine le_of_tendsto (power_limit hS hl (2*n) (componentTest i f)) ?_
  filter_upwards [hb] with j hj
  obtain ⟨h, hu⟩ := hj
  let v := varianceUnit _ h.positive.twoPoint_nonneg
  exact (power_compare (S := S) (ρ j) (a j) (z j) v hu n (componentTest i f)).trans
    (mul_le_mul_of_nonneg_left
      (h.pressure.even_le h.reflected.stationary (lattice_scaled hS v) (a j) i f n)
      (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
