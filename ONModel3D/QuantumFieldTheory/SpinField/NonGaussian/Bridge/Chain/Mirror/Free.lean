module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Box
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Positive

/-! Reflection positivity of the doubly marked bridges in large free boxes. The magnetic window is any real combination of nonnegative windows that is symmetric in a lattice mirror, and the two double windows are mirror images on its two sides. The box is chosen after the windows, so close to the free state that the error beats every exponential of the window size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter Set StatisticalMechanics.PhaseDiagram
open StatisticalMechanics StatisticalMechanics.LayerBridge.Capacity
open StatisticalMechanics.LeeYang (mean)
open Projection
open Probe (field)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ENNReal Topology
open Signed (Trial Sequence)
variable {D Λ : Finset Site} {v V V' : Site → ℝ} {s c : ℝ}

private theorem spread_sum (hD : D ⊆ Λ) (hV : ∀ x, V x ≠ 0 → x ∈ D) (F : Site → ℝ) :
    (∑ x ∈ D, V x * F x) = ∑ y : ↥Λ, V y.val * F y.val := by
  rw [Finset.sum_coe_sort Λ (fun x => V x * F x)]
  exact Finset.sum_subset hD fun x _ hx => by
    rw [not_not.mp (mt (hV x) hx),zero_mul]

theorem box_mean (hD : D ⊆ Λ) (hV : ∀ x, V x ≠ 0 → x ∈ D) (hV' : ∀ x, V' x ≠ 0 → x ∈ D)
    (hv : ∀ x, v x ≠ 0 → x ∈ D) (s c : ℝ) :
    (∫ σ, siteWave D V V' v s c σ ∂(XY.freeLaw betaChi Λ).toMeasure) =
      mean (LY.energy (freeGraph NonGaussian.Threshold.betaChi_pos.le Λ) 1)
        (fun η => (dial (fun x => V x.val) 1 η - c) * (dial (fun x => V' x.val) 1 η - c) *
          Real.exp (s * field (fun x => v x.val) 1 η)) := by
  have hf (η : Pattern 2 Λ) (y : ↥Λ) : fillRegion Λ XY.aligned η y.val = η y := by
    simp [fillRegion]
  have hd {F : Site → ℝ} (hF : ∀ x, F x ≠ 0 → x ∈ D) (η : Pattern 2 Λ) :
      siteDial D F (fillRegion Λ XY.aligned η) = dial (fun x : ↥Λ => F x.val) 1 η := by
    rw [siteDial,spread_sum hD hF (fun x =>
      (((XY.point (fillRegion Λ XY.aligned η x) : Circle) : ℂ)^2).re)]
    exact Finset.sum_congr rfl fun y _ => by
      rw [hf]
      simp only [Prediction.Clone.amplitude,Pi.one_apply,Real.sqrt_one,Complex.ofReal_one,one_mul]
      rfl
  have hp (η : Pattern 2 Λ) :
      siteField D v (fillRegion Λ XY.aligned η) = field (fun x : ↥Λ => v x.val) 1 η := by
    rw [siteField,spread_sum hD hv (fun x => (fillRegion Λ XY.aligned η x).val 0),Probe.field,
      StatisticalMechanics.LeeYang.projection]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by
      rw [hf,profile,Pi.one_apply,Real.sqrt_one,mul_one]
  rw [Prediction.free_integral NonGaussian.Threshold.betaChi_pos.le Λ (continuous_siteWave ..),
    ← LY.partition_eq,mean]
  simp only [siteWave,hd hV,hd hV',hp]
  rfl

/-- Total size of the windows of one experiment on its set of sites. -/
def size {P : Type} [Fintype P] (D : Finset Site) (u : P → Site → ℝ) (W : Site → ℝ) :=
  ∑ x ∈ D, ((∑ p, |u p x|) + |W x|)

theorem error_small (τ c T : ℝ) (hT : 0 ≤ T) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, ∀ z : ℝ, 0 ≤ z →
      (1+z+|c|)^2 * Real.exp (2 * |τ| * (T*z)) * Real.exp (-(K*(1+z))) ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+|c|)^2/ε)
  refine ⟨2+2 * |τ| * T+n,fun z hz => ?_⟩
  have h₁ : (1+z+|c|)^2 ≤ (1+|c|)^2 * Real.exp (2*(1+z)) := by
    have ha : 1+z+|c| ≤ (1+|c|) * Real.exp (1+z) := by
      have hx := Real.add_one_le_exp (1+z)
      have := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1+|c| by positivity)
      linarith only [this,mul_nonneg (abs_nonneg c) hz,abs_nonneg c,hz]
    have := pow_le_pow_left₀ (by positivity) ha 2
    rwa [mul_pow,← Real.exp_natCast_mul,Nat.cast_two] at this
  have h₂ : (n:ℝ) ≤ Real.exp (n*(1+z)) := by
    have hx := Real.add_one_le_exp ((n:ℝ)*(1+z))
    linarith only [hx,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hz]
  have h₃ : (1+|c|)^2 ≤ ε * Real.exp (n*(1+z)) := by
    have := (div_lt_iff₀ he).mp (hn.trans_le h₂)
    linarith only [this]
  calc
    _ ≤ (1+|c|)^2 * Real.exp (2*(1+z)) * Real.exp (2 * |τ| * (T*z)) *
        Real.exp (-((2+2 * |τ| * T+n)*(1+z))) := by gcongr
    _ = (1+|c|)^2 * Real.exp (-(2 * |τ| * T)) * Real.exp (-(n*(1+z))) := by
      rw [mul_assoc ((1+|c|)^2) (Real.exp (2*(1+z))),mul_assoc ((1+|c|)^2),mul_assoc ((1+|c|)^2),
        ← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 2
      ring
    _ ≤ (1+|c|)^2 * 1 * Real.exp (-(n*(1+z))) := by
      gcongr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    _ ≤ ε := by
      rw [mul_one,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
