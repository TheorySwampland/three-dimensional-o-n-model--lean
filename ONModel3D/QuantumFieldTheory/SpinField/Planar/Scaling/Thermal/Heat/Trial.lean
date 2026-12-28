module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Marking
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Common

/-! Realize the signed magnetic test and the heat insertion on the
same row as the one-sided budget. The constant of the quadratic is
fixed by the measured bond and the normalization of the external word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter MeasureTheory Set StatisticalMechanics.PhaseDiagram XY QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℝ} {ℓ : ℕ → ℕ}

/-- The hypotheses of the two-copy test before integration. The local
magnetic word class supplies `w` at the larger arity. At very close pairs
the estimate is purely polynomial. The lattice exponent `Δ'` need not
equal the exponent `Δ` of the limiting kernel. -/
structure Trial (m : Marking ν t ℓ) (S B w L : ℝ) where
  direction : Fin 3
  count : ℕ → ℕ
  charge : ∀ n, Fin (count n) → Charge Site
  weight : ∀ n, Fin (count n) → ℝ
  center : ℕ → ℝ
  arity : ℕ
  K : Fin arity → Set (Point 2 × Point 2)
  compact : ∀ i, IsCompact (K i)
  g : ℕ → Diagonal.Positions (Fin arity) → ℝ
  f : Diagonal.Positions (Fin arity) → ℝ
  linear : Tendsto (fun n => (Unit.p ν (ℓ n))⁻¹ *
    Angle.linear (readCharge (freeState (temperature betaChi (Unit.T ν) (ℓ n) t)))
      (m.word n) (m.bondCharge direction n) (center n) (charge n) (weight n)) atTop (𝓝 L)
  square : ∀ᶠ n in atTop, (∫ z, g n z ∂Diagonal.domain K) =
    (Unit.p ν (ℓ n))⁻¹ *
      Angle.square (readCharge (freeState (temperature betaChi (Unit.T ν) (ℓ n) t)))
        (m.word n) (m.bondCharge direction n) (center n) (charge n) (weight n)
  measurable : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) (Diagonal.domain K)
  lattice : ∃ Δ' R : ℝ, 0 < Δ' ∧ Δ' < 3/4 ∧ 0 ≤ R ∧
    ∀ᶠ n in atTop, ∀ᵐ z ∂Diagonal.domain K, |g n z| ≤ R * Diagonal.cost (4*Δ') z
  separated : ∀ z, (∀ i, 0 < Diagonal.gap z i) → Tendsto (fun n => g n z) atTop (𝓝 (f z))
  split : ∃ Δ q M D C : ℝ, 0 < Δ ∧ 4*Δ < q ∧ q < 3 ∧ M + 11 ≤ D * (q - 4*Δ) ∧
    0 ≤ C ∧ C * (∫ z, Diagonal.envelope q z ∂Diagonal.domain K) ≤ B ∧
    Diagonal.Far K Δ D S w C f ∧ Diagonal.Near K Δ M D S C f

theorem Trial.quadratic {m : Marking ν t ℓ} {S B w L : ℝ} (d : Trial m S B w L)
    (hS : 1 ≤ S) :
    Quadratic m.value w L (∫ z, d.f z ∂Diagonal.domain d.K) B (S ^ (-(11 : ℝ))) := by
  obtain ⟨Δ', R, hΔ', h₃', hR, hb⟩ := d.lattice
  obtain ⟨Δ, q, M, D, C, hΔ, hq, h₃, hd, hC, hB, hf, hn⟩ := d.split
  have hτ : ∀ᶠ n in atTop, 0 ≤ (Unit.p ν (ℓ n))⁻¹ :=
    Eventually.of_forall fun n => inv_nonneg.mpr (Unit.p_nonneg ν _)
  have hp := zero_lt_one.trans_le hS
  exact (Diagonal.quadratic (I := fun n => Fin (d.count n)) (s := d.charge)
    (c := d.weight) (b := d.center) (r := m.bondCharge d.direction) (p := m.word)
    d.compact hΔ' h₃' hR hΔ hq h₃ hd hS hC m.positive_temperature hτ
    (m.ratio d.direction) d.linear d.square d.measurable hb d.separated hf hn).enlarge hB
      (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
