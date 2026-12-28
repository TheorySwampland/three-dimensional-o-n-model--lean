module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Spacing

/-!
# The cost of the unopened tensor slots

Each new pair contributes at most three powers from its coefficient
and two powers for each of the new magnetic arguments. Thus seven
powers per slot suffice for the exterior norm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior

open Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a r : ℝ}
    {ι X E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ι → ℝ} {C : ℝ} {d : ℕ} {F : (ι → ℝ) → X → E}

open Stress.Geometry Insertion Insertion.Radial

variable {q δ : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}

open Insertion.Radial (Index coefficient amplitude)
open Fixed.Shell.Visitor (labels)

/-- The coefficient with the width factor removed. -/
def amount (Δ B : ℝ) (A : Tensor) (i : Index) : ℝ :=
  |-(3 * Δ) / (8 * Real.pi * B)| * (1/2) * |weight A i.1 i.2.1|

theorem amount_nonneg (Δ B : ℝ) (A : Tensor) (i : Index) : 0 ≤ amount Δ B A i := by
  unfold amount
  positivity

theorem coefficient_bound (hΔ : 0 ≤ Δ) (hu : Δ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) {t : ℝ} (h : δ ≤ t)
    (B : ℝ) (A : Tensor) (i : Index) :
    |coefficient Δ B t A i| ≤ amount Δ B A i * (δ⁻¹)^3 := by
  have hpow : (2*t) ^ (2*Δ-3) ≤ (δ⁻¹)^3 := by
    refine (Real.rpow_le_rpow_of_nonpos hδ (by linarith : δ ≤ 2*t)
      (by linarith : 2*Δ-3 ≤ 0)).trans
      ((Real.rpow_le_rpow_of_exponent_ge hδ h₁ (by linarith : -3 ≤ 2*Δ-3)).trans_eq ?_)
    rw [Real.rpow_neg hδ.le, Real.rpow_ofNat, inv_pow]
  have ht := hδ.trans_le h
  rw [coefficient,Insertion.Radial.amplitude,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤
    (2*t) ^ (2*Δ-3) / 2 by positivity)]
  refine le_trans (b := amount Δ B A i * (2*t) ^ (2*Δ-3)) ?_
    (mul_le_mul_of_nonneg_left hpow (amount_nonneg ..))
  exact le_of_eq (by unfold amount; ring)

def rate (q : ℝ) (n : ℕ) : ℝ :=
  q ^ 3 * Wick.count n * ((n:ℝ)+2)^n

theorem rate_nonneg (hq : 0 < q) (n : ℕ) : 0 ≤ rate q n := by
  unfold rate Wick.count
  positivity

theorem measure_rate (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hq : 0 < q) (l : Fin n → Fin 2) (hy : Spaced δ y)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hx : ∀ i, δ ≤ radius (y i - x))
    (hd : ∀ i, 2 ≤ q * radius (y i - x)) :
    ‖Expansion.measure (magneticExtension K) Δ l q x y‖ ≤
      rate q n * (δ⁻¹)^(2*n) := by
  have hn : 0 ≤ Wick.count n := by unfold Wick.count; positivity
  have hw := ordered_le (by linarith [h.lower] : 0 ≤ Δ) (by linarith [h.upper]) hδ h₁ hx hy
  refine (measure_ordered hν hS h hq l (hy.injective hδ) hd).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hn)
      (pow_nonneg hq.le 3)).trans_eq ?_)
  rw [rate,mul_pow,← pow_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior
end
