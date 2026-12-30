module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Free

/-! Monotone and scaled box sums, and the pairing bound for all spin
moments, at every temperature of the band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Pairing

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem twoPoint_nonneg (hν : Row β ν) (x : Site) : 0 ≤ twoPoint ν x :=
  hν.input.positive.twoPoint_nonneg x

theorem one_le_boxSum (hν : Row β ν) (n : ℕ) : 1 ≤ boxSum ν n :=
  Critical.one_le_susceptibility hν.twoPoint_nonneg n

theorem boxSum_mono (hν : Row β ν) : Monotone (boxSum ν) :=
  Critical.susceptibility_mono hν.twoPoint_nonneg

theorem boxSum_scale (hν : Row β ν) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    boxSum ν n / (n : ℝ)^2 ≤ slidingConstant * (boxSum ν m / (m : ℝ)^2) :=
  sliding_of_reflection hν.reflected hν.input.symmetric hν.twoPoint_nonneg hm hmn

theorem signed (hν : Row β ν) :
    QFTInfra.LatticeMaximalCorrelation.IsReflectionPositiveState ν.toMeasure ∧
      IsSpinSymmetric ν ∧ HasPositiveSpinMoments ν :=
  ⟨hν.reflected,hν.input.symmetric,hν.input.positive⟩

variable {n : ℕ}

/-- Every spin moment is bounded by the sum over pairings of equal components. -/
theorem spinMoment_bound (hν : Row β ν) (l : Fin n → Fin 2) (z : Fin n → Site) :
    0 ≤ spinMoment ν l z ∧
    spinMoment ν l z ≤ pairSum (sameColor l (fun i j => twoPoint ν (z j - z i) / 2)) Finset.univ := by
  have h := hν.input
  have ho : OppositeAxes ν 0 1 := hν.state ▸ Bridge.freeState_opposite hν.pos.le
  let S := Finset.univ.image z
  let c (i : Fin n) (x : Site) : ℝ := if x = z i then 1 else 0
  have hc (i) (x) (_ : x ∈ S) : 0 ≤ c i x := by unfold c; split <;> norm_num
  have he (i : Fin n) (σ : SpinConfiguration 2) (b : Fin (2 : ℕ+)) :
      weightedSpin S (c i) σ b = (σ (z i)).val b := by
    have hi : z i ∈ S := Finset.mem_image_of_mem z (Finset.mem_univ i)
    simp [weightedSpin_apply,c,ite_mul,hi]
  have hp : weightedPair ν S c = fun i j => twoPoint ν (z j - z i) / 2 := by
    funext i j
    simp only [weightedPair,he,h.symmetric.coordinate_pair h.reflected.stationary]
    rw [Threshold.twoPoint_eq]
    norm_num
  have hw := weighted_le_sameColor h.symmetric h.positive ho hc l Finset.univ
  rw [hp] at hw
  refine ⟨h.positive n l z,le_trans (le_of_eq ?_) hw⟩
  exact integral_congr_ae (Eventually.of_forall fun σ =>
    Finset.prod_congr rfl fun i _ => (he i σ (l i)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
