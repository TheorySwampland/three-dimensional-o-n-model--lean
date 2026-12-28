module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Speed
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Principal momenta and logarithmic energy on the retained band -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


namespace Joint

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {L : Layer ν t H}
    {R : ℝ} {j k : Fin 3}

variable (J : Joint L K)

/-- The lattice cone written without a logarithm at zero transfer. -/
def Axial (j : Fin 3) : Prop :=
  ∀ z, 4 * J.level z ≤ 1 + J.level z ^ 2 +
    2 * J.level z * (J.chi (along j 1) z).re

def band (R : ℝ) : Set K := {z | Real.exp (-(R ^ (-(1/4 : ℝ)))) ≤ J.level z}

theorem band_closed (R : ℝ) : IsClosed (J.band R) :=
  isClosed_le continuous_const J.level.continuous

instance band_compact (R : ℝ) : CompactSpace (J.band R) :=
  isCompact_iff_compactSpace.mp (J.band_closed R).isCompact

theorem positive (z : J.band R) : 0 < J.level z :=
  (Real.exp_pos _).trans_le z.property

def energy (R : ℝ) : C(J.band R, ℝ) :=
  ⟨fun z => -Real.log (J.level z),
    ((J.level.continuous.comp continuous_subtypeVal).log fun z => (J.positive z).ne').neg⟩

theorem energy_nonneg (z : J.band R) : 0 ≤ J.energy R z :=
  neg_nonneg.mpr (Real.log_nonpos (J.level_nonneg z) (J.level_le z))

theorem energy_le (z : J.band R) : J.energy R z ≤ R ^ (-(1/4 : ℝ)) := by
  have h := Real.log_le_log (Real.exp_pos _) z.property
  rw [Real.log_exp] at h
  change -Real.log (J.level z) ≤ _
  linarith only [h]

theorem exp_energy (z : J.band R) : Real.exp (-(J.energy R z)) = J.level z := by
  change Real.exp (- -Real.log _) = _
  rw [neg_neg, Real.exp_log (J.positive z)]

theorem phase_re_pos (hR : 1 ≤ R) (hj : J.Axial j) (z : J.band R) :
    0 < (J.chi (along j 1) z).re := by
  have ht : R ^ (-(1/4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  have he : 1 / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    simpa using Real.exp_one_lt_three
  have hp : 1 / 3 < J.level z :=
    he.trans_le ((Real.exp_le_exp.mpr (neg_le_neg ht)).trans z.property)
  have hq := mul_le_of_le_one_right (J.level_nonneg z) (J.level_le z)
  have hu := hj z
  by_contra! h
  linarith only [hp, hq, hu,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (J.level_nonneg z)) h]

def momentum (hR : 1 ≤ R) (hj : J.Axial j) : C(J.band R, ℝ) :=
  ⟨fun z => (J.chi (along j 1) z).arg, Complex.continuousOn_arg.comp_continuous
    ((J.chi (along j 1)).continuous.comp continuous_subtypeVal)
    (fun z => Or.inl (J.phase_re_pos hR hj z))⟩

theorem momentum_exp (hR : 1 ≤ R) (hj : J.Axial j) (z : J.band R) :
    Complex.exp ((J.momentum hR hj z : ℂ) * Complex.I) = J.chi (along j 1) z := by
  have h := Complex.norm_mul_exp_arg_mul_I (J.chi (along j 1) z)
  rw [J.chi_norm, Complex.ofReal_one, one_mul] at h
  exact h

theorem cosh_bound (hj : J.Axial j) (z : J.band R) :
    2 ≤ Real.cosh (J.energy R z) + Real.cos (J.chi (along j 1) z).arg := by
  have h := Complex.norm_mul_cos_arg (J.chi (along j 1) z)
  rw [J.chi_norm, one_mul] at h
  have hu : Real.exp (J.energy R z) = (J.level z)⁻¹ := by
    rw [← J.exp_energy z, Real.exp_neg, inv_inv]
  rw [Real.cosh_eq, hu, J.exp_energy, h]
  have hp := J.positive z
  field_simp
  linarith only [hj z]

theorem low (hR : 1 ≤ R) (hj : J.Axial j) (z : J.band R) :
    Cone.Low 3 R (J.energy R z) (J.momentum hR hj z) :=
  Cone.low hR (J.energy_nonneg z) (J.energy_le z)
    (Complex.abs_arg_le_pi _) (J.cosh_bound hj z)

def modes (hR : 1 ≤ R) (hj : J.Axial j) (hk : J.Axial k) :
    Cone.Modes (J.band R) 3 R :=
  ⟨J.energy R, J.momentum hR hj, J.momentum hR hk, J.low hR hj, J.low hR hk⟩

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
