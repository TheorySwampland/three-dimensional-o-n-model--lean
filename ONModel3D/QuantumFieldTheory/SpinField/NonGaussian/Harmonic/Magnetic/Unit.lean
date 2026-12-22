module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Covariance
public import NonzeroQFT.HankelBump

/-! Convert between the field normalization and the real magnetic spin normalized by its axial two-point value. Each conversion contributes one cell volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical (Spacing RealTest windowPair componentTest)
open OrderedPhase (samplePoint)
open OrderedPhase.Rotation (averaged gridAverage)
open Volume (density mass)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {v : ℕ → ℕ} {η : ℝ} {i : ℕ} {f g : RealTest}

open Critical (spinMoment sampleCoeff gridMass)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
variable {k : ℕ} {X : Config 2 k} {l : Fin k → Fin 2} {w : Fin k → RealTest}
    {t ε A : ℝ}

def convert (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) :=
  Real.sqrt (2 * (boxSum ν (2^i) / (((2:ℝ)^i)^3 * Threshold.axial ν (2^i))))

def realUnit (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) :=
  Real.sqrt 2 / Real.sqrt (Threshold.axial ν (2^i))

def normal (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) :=
  Real.sqrt (2 * mass ν atTop v 1)

theorem normal_sq (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) :
    normal ν v ^ 2 = 2 * mass ν atTop v 1 :=
  Real.sq_sqrt (by have := Volume.mass_pos h hη zero_lt_one; positivity)

theorem convert_limit (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) :
    Tendsto (fun n => convert ν (v n)) atTop (𝓝 (normal ν v)) :=
  ((Volume.unit_mass h hη).const_mul 2).sqrt

theorem convert_eq (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) :
    convert ν i * Critical.amplitude ν (2^i) = (unit i)^3 * realUnit ν i := by
  have ha := Threshold.axial_pos hν (2^i)
  have hx := Threshold.boxSum_pos hν (2^i)
  rw [convert,Critical.amplitude,← Threshold.boxSum_eq,realUnit,unit]
  push_cast
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,inv_pow,div_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt ha.le]
  field_simp

def response (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ)
    (l : Fin k → Fin 2) (x : Fin k → Site) := (realUnit ν i)^k * spinMoment ν l x

def weight (i : ℕ) (w : Fin k → RealTest) (x : Fin k → Site) :=
  ∏ j, unit i ^ 3 * w j (point i (x j))

theorem convert_word (hν : IsFreeBoundaryState betaChi ν) (i : ℕ)
    (l : Fin k → Fin 2) (w : Fin k → RealTest) (x : Fin k → Site) :
    (convert ν i)^k * ((∏ j, sampleCoeff ν (mesh i) (w j) (x j)) * spinMoment ν l x) =
      weight i w x * response ν i l x := by
  simp only [weight,response,sampleCoeff,radius,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  rw [← mul_assoc,← mul_assoc,← mul_pow,convert_eq hν,mul_pow]
  change ((unit i ^ 3)^k * realUnit ν i ^ k) * (∏ j, w j (point i (x j))) *
    spinMoment ν l x = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end
