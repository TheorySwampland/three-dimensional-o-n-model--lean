module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph

/-! Densities and increments of one layer record, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction

section

variable {β : ℝ}

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

namespace SmallWindow
open Stress.Fixed.Construction.SmallWindow

theorem even_moment_le (hν : Row β ν)
    {Y : Finset Site} {c : Site → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hb : spinForm ν Y (fun y => |c y|) ≤ L)
    (i : Fin (2 : ℕ+).val) (k : ℕ) :
    (∫ σ, |∑ y ∈ Y, c y * (σ y).val i| ^ (2*k) ∂ν.toMeasure) ≤
      2 * (4 * Real.exp 1 * k) ^ k * L ^ k := by
  have hi := hν.input
  have hs : (∫ σ, weightedSpin Y c σ i ^ 2 ∂ν.toMeasure) ≤ Real.sqrt L ^ 2 := by
    rw [hi.symmetric.integral_weightedSpin_sq hi.reflected.stationary, Real.sq_sqrt hL]
    refine (div_le_div_of_nonneg_right ((spinForm_le_abs
      hi.positive.twoPoint_nonneg Y c).trans hb) (by positivity)).trans ?_
    exact div_le_self hL (by norm_num)
  have he (t : ℝ) : (∫ σ, Real.exp (t * weightedSpin Y c σ i) ∂ν.toMeasure) ≤
      Real.exp ((t * Real.sqrt L) ^ 2) := by
    simp only [weightedSpin_apply, Finset.mul_sum, ← mul_assoc]
    refine (hi.pressure i Y (fun y => t * c y)).trans (Real.exp_le_exp.mpr ?_)
    have eq : spinForm ν Y (fun y => |t * c y|) = t ^ 2 * spinForm ν Y (fun y => |c y|) := by
      simp only [spinForm, Finset.mul_sum, abs_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← sq_abs t]
      ring
    rw [eq, mul_pow, Real.sq_sqrt hL]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
      (by positivity)).trans ?_
    exact div_le_self (mul_nonneg (sq_nonneg _) hL) (by norm_num)
  have ht := even_integral_le_of_exp ν (continuous_weightedSpin_apply 2 Y c i)
    (Real.sqrt_nonneg _) hs he k
  rw [pow_mul (Real.sqrt L), Real.sq_sqrt hL] at ht
  simpa only [weightedSpin_apply, (even_two_mul k).pow_abs] using ht

end SmallWindow

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Layer

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement Stress.Fixed.Construction.Displacement.Report Stress.Fixed.Construction.Displacement.Report.Layer

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology

variable (β) in
/-- The conditional density at the observed pattern relative to product Haar measure. -/
def density (U : Finset Site) (σ : SpinConfiguration 2) : ℝ :=
  conditionalDensity β U σ (LayerBridge.Exterior.read U σ)

variable (β) in
/-- Entropy in the finite region given all exterior spins. -/
def E (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Finset Site) : ℝ :=
  -(∫ σ, Real.log (density β U σ) ∂ν.toMeasure)

variable (β) in
/-- Entropy of the unconditional marginal in the same units. -/
def marginalEntropy (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : Finset Site) : ℝ :=
  -(∫ σ, Real.log (windowDensity 2 B (β, ν) (LayerBridge.Exterior.read B σ)) ∂ν.toMeasure)

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B U V : Finset Site}

theorem density_pos (U : Finset Site) (σ : SpinConfiguration 2) :
    0 < density β U σ := conditionalDensity_pos _ _ _ _

theorem continuous_density (U : Finset Site) : Continuous (density β U) :=
  (continuous_conditionalDensity 2 U).comp
    ((continuous_const.prodMk continuous_id).prodMk (LayerBridge.Exterior.continuous_read U))

theorem continuous_log_density (U : Finset Site) :
    Continuous fun σ => Real.log (density β U σ) :=
  (continuous_density U).log fun _ => (density_pos _ _).ne'

theorem density_fill (U : Finset Site) (σ : SpinConfiguration 2) (ζ : Pattern 2 U) :
    density β U (fillRegion U σ ζ) = conditionalDensity β U σ ζ := by
  simp only [density, fill_read, conditionalDensity, weight_fill, fill_twice]

theorem update_fill (h : B ⊆ U) (σ : SpinConfiguration 2) (ξ : Pattern 2 B) :
    updateLaw β U (fillRegion B σ ξ) = updateLaw β U σ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let G : C(SpinConfiguration 2,ℝ) := ⟨F,F.continuous⟩
  change (∫ τ, G τ ∂(updateLaw β U (fillRegion B σ ξ)).toMeasure) =
    ∫ τ, G τ ∂(updateLaw β U σ).toMeasure
  rw [integral_updateLaw, integral_updateLaw]
  simp only [resample, finiteExpectation, weight_fill, fill_of_subset h]

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology

variable (β) in
/-- Conditional mutual information of the finite true-spin sets P
and Q when the spins on J are known. -/
def cmi (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P Q : Finset Site) : ℝ :=
  marginalEntropy β ν (J ∪ P) + marginalEntropy β ν (J ∪ Q) -
    marginalEntropy β ν ((J ∪ P) ∪ Q) - marginalEntropy β ν J

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Layer
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Gap.Screen.Dose

open Stress Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Gap.Screen Stress.Fixed.Gap.Screen.Dose

section

variable {β : ℝ}

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

open LayerBridge.Twist (graphWeight edgeCharge)


variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {L : ↥(incidentBonds Ω) → ℝ} {H : Site → ℝ}

variable [Coupling β] in
theorem real_div_free (hν : Row β ν) (o : ↥Ω) (i j : ↥Ω) :
    Twist.average (induced β o Ω) (fun z => XY.re (z i / z j)) ≤
      twoPoint ν (j.val - i.val) := by
  have he := Scaling.Thermal.Dose.pair_free_le (coupling_pos β).le i.property j.property
  rw [Scaling.Thermal.Dose.pair_charge _ i j,
    XY.readings_free β (Finset.Subset.refl Ω) (Finset.Subset.refl Ω)] at he
  rw [induced_angle, Threshold.twoPoint_eq, hν.state]
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one] at he
  exact he

variable [Coupling β] in
theorem K_le_free (hν : Row β ν) (o : ↥Ω)
    (hL : 0 ≤ L) (hle : L ≤ XY.freeCoupling β Ω Ω) (hH : 0 ≤ H)
    (i j : ↥Ω) :
    K (Twist.graphWeight (first o) (last o) L) H i j ≤ twoPoint ν (j.val - i.val) := by
  refine (K_anti _ _ hL le_rfl hH i j).trans ((K_le_pair _ _ hL i j).trans ?_)
  refine le_trans ?_ (real_div_free hν o i j)
  have he := XY.comparison (Twist.edgeCharge (first o) (last o)) hL hle 1
    (XY.evaluation i / XY.evaluation j) 1
  rw [induced, Twist.graphWeight_eq, Twist.graphWeight_eq]
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one] at he
  exact he

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Gap.Screen.Dose
end
