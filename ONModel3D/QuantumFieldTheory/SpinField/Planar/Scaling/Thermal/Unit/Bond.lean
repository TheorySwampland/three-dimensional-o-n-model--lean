module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Tangent

/-! The common nearest-neighbour thermal unit of xy-cft/temperature/unit.md.
The bond is parallel to the first axis. The separation is along the second
axis, so both sites lie in a single layer of the transfer direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 axisReflection covariance_comp)
open NonGaussian (betaChi)

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

/-- The centered dot product on an outgoing bond, in the given state. -/
def U (x : Site) : C(SpinConfiguration 2, ℝ) :=
  bondValue 2 (x,0) - ContinuousMap.const _ (readings ν (bondValue 2 (x,0)))

/-- The two parallel bonds have the same orientation and no shared
endpoint at positive transverse separation. -/
def heatCov (n : ℕ) : ℝ :=
  covariance (bondValue 2 (0,0)) (bondValue 2 (Pi.single 1 (n : ℤ),0)) ν.toMeasure

def p (n : ℕ) : ℝ := Real.sqrt (heatCov ν n)

def T (n : ℕ) : ℝ := (n : ℝ) ^ 3 * p ν n

theorem heatCov_eq (n : ℕ) :
    heatCov ν n = ∫ σ, U ν 0 σ * U ν (Pi.single 1 (n : ℤ)) σ ∂ν.toMeasure := rfl

theorem bond_local (x : Site) :
    IsLocalL2 ν.toMeasure {x, x + Pi.single 0 1} (bondValue 2 (x,0)) :=
  Decay.Current.local_of ν (bondValue 2 (x,0)).continuous fun σ τ h => by
    simp only [bondValue_apply, target, h x (by simp), h (x + Pi.single 0 1) (by simp)]

theorem bond_plane :
    ({0, (0 : Site) + Pi.single 0 1} : Set Site) ⊆ {x | 0 ≤ (Normal.axis 1).ht x} := by
  simp [Set.insert_subset_iff]

theorem bond_mirror (k : ℤ) :
    (fun σ : SpinConfiguration 2 => bondValue 2 (0,0) (σ ∘ (Normal.axis 1).mirror k)) =
      bondValue 2 (Pi.single 1 k,0) := by
  have he (x : Site) (hx : x 1 = 0) : (Normal.axis 1).mirror k x = Pi.single 1 k + x := by
    rw [Normal.axis_mirror]
    funext i
    by_cases hi : i = 1
    · simp [axisReflection,hi,hx]
    · simp [axisReflection,hi]
  funext σ
  simp only [bondValue_apply, Function.comp_apply, target, zero_add, he 0 rfl,
    he (Pi.single 0 1) (by simp), add_zero]

variable {ν}

theorem heatCov_pair (hν : IsFreeBoundaryState betaChi ν) :
    heatCov ν = (Normal.axis 1).pair ν.toMeasure 0 (bondValue 2 (0,0)) (bondValue 2 (0,0)) := by
  funext n
  let x : Site := Pi.single 1 (n : ℤ)
  have he (y : Site) : bondValue 2 (y,0) ∘ QFTInfra.LatticeMaximalCorrelation.translate x =
      bondValue 2 (x + y,0) := by
    funext σ
    simp only [Function.comp_apply, bondValue_apply, QFTInfra.LatticeMaximalCorrelation.translate,
      target, add_assoc]
  have ht := covariance_comp ((NonGaussian.Threshold.reflected hν).1.stationary x)
    (bond_local ν 0).memLp (bond_local ν (-x)).memLp
  rw [he, he, add_zero, add_neg_cancel, covariance_comm] at ht
  rw [Normal.pair, zero_sub, bond_mirror, Pi.single_neg]
  exact ht

theorem heatCov_nonneg (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    0 ≤ heatCov ν n := by
  rw [heatCov_pair hν]
  exact (Normal.axis 1).pair_nonneg (NonGaussian.Threshold.reflected hν).1
    (Set.finite_singleton _ |>.insert _) bond_plane (bond_local ν 0) n

theorem heatCov_antitone (hν : IsFreeBoundaryState betaChi ν) : Antitone (heatCov ν) := by
  rw [heatCov_pair hν]
  exact (Normal.axis 1).pair_antitone (NonGaussian.Threshold.reflected hν).1
    (Set.finite_singleton _ |>.insert _) bond_plane (bond_local ν 0)

theorem heatCov_le_one (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    heatCov ν n ≤ 1 := by
  rw [heatCov_pair hν]
  exact ((Normal.axis 1).pair_le_variance (NonGaussian.Threshold.reflected hν).1
    0 (bond_local ν 0).memLp n).trans
      (Decay.Current.variance_one (bondValue 2 (0,0)).continuous (abs_bondValue_le _))

theorem p_sq (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    p ν n ^ 2 = heatCov ν n := Real.sq_sqrt (heatCov_nonneg hν n)

theorem p_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) : 0 ≤ p ν n :=
  Real.sqrt_nonneg _

theorem p_antitone (hν : IsFreeBoundaryState betaChi ν) : Antitone (p ν) :=
  fun _ _ h => Real.sqrt_le_sqrt (heatCov_antitone hν h)

theorem p_le_one (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : p ν n ≤ 1 :=
  (Real.sqrt_le_sqrt (heatCov_le_one hν n)).trans_eq Real.sqrt_one

theorem T_sq (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    T ν n ^ 2 = (n : ℝ) ^ 6 * heatCov ν n := by
  rw [T, mul_pow, p_sq hν, ← pow_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
end
