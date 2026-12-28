module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Mixed
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Ward

/-!
# The three types of pair in a marked magnetic word

Pairings between the marked sites and the windows use a row estimate.
Pairings of two windows can instead be bounded by their second moments.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open StatisticalMechanics.PhaseDiagram

namespace SmallWindow.Leg

/-- An individual spin normalized at the width of the marked pair. -/
def pin (z : Spacing → Spacing) (R : ℕ+) (x : Site) : Leg :=
  ⟨{x}, fun _ => (z (inverseWidth R)).val⟩

/-- A signed magnetic sum normalized at the original grid spacing. -/
def window (z : Spacing → Spacing) (a : Spacing) (Y : Finset Site) (g : Site → ℝ) : Leg :=
  ⟨Y, fun y => a.val ^ 3 * (z a).val * g y⟩

theorem pair_pin (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing)
    (R : ℕ+) (x : Site) (Y : Leg) :
    pair ν (pin z R x) Y =
      ∑ y ∈ Y.sites, ((z (inverseWidth R)).val * |Y.coeff y|) * (twoPoint ν (y - x) / 2) := by
  have h := Mesh.input_of_free hν
  have hc (y : Site) : Continuous fun σ : SpinConfiguration 2 => (σ y).val 0 := by
    have h' := continuous_read ⟨{y}, fun _ => 1⟩ 0
    unfold read at h'
    simpa using h'
  let q := (z (inverseWidth R)).val
  have hi (y : Site) : Integrable (fun σ : SpinConfiguration 2 =>
      q * (σ x).val 0 * (|Y.coeff y| * (σ y).val 0)) ν.toMeasure :=
    ((continuous_const.mul (hc x)).mul (continuous_const.mul (hc y))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [pair, pin, positive, read, Finset.sum_singleton, abs_of_pos (z _).property,
    Finset.mul_sum]
  rw [integral_finsetSum _ (fun y _ => hi y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [mul_mul_mul_comm q _ |Y.coeff y|, integral_const_mul,
    h.symmetric.coordinate_pair h.reflected.stationary, Threshold.twoPoint_eq]
  norm_num [q]

theorem pair_pin_pin_le (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing)
    (R : ℕ+) (x y : Site) :
    pair ν (pin z R x) (pin z R y) ≤ (z (inverseWidth R)).val ^ 2 * twoPoint ν (y - x) := by
  rw [pair_pin hν]
  simp only [pin, Finset.sum_singleton, abs_of_pos (z _).property, ← sq]
  exact mul_le_mul_of_nonneg_left
    (div_le_self (Threshold.twoPoint_nonneg hν _) one_le_two) (sq_nonneg _)

theorem pair_pin_window_le (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing)
    (R : ℕ+) (x : Site) (a : Spacing) {Y : Finset Site} {g : Site → ℝ} {A : ℝ}
    (hg : ∀ y ∈ Y, |g y| ≤ A) :
    pair ν (pin z R x) (window z a Y g) ≤ A *
      ((z (inverseWidth R)).val * (a.val ^ 3 * (z a).val) * ∑ y ∈ Y, twoPoint ν (y - x)) := by
  rw [pair_pin hν, Finset.mul_sum, Finset.mul_sum]
  simp only [window, abs_mul, abs_of_pos (pow_pos a.property 3), abs_of_pos (z a).property]
  refine Finset.sum_le_sum fun y hy => ?_
  have hv := Threshold.twoPoint_nonneg hν (y - x)
  have hw := mul_nonneg (z (inverseWidth R)).property.le
    (mul_nonneg (pow_nonneg a.property.le 3) (z a).property.le)
  rw [← mul_assoc _ _ |g y|]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hg y hy) hw)
    (div_le_self hv one_le_two) (div_nonneg hv zero_le_two)
    (mul_nonneg hw ((abs_nonneg _).trans (hg y hy)))).trans_eq ?_
  ring

theorem window_variance_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {d r : ℝ}
    (hd : Δ < d) (hd' : d < 1) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ u : ℝ, ∀ x : Site,
      ∀ Y : Finset Site, ∀ g : Site → ℝ, ∀ A : ℝ, a.val ≤ u → u ≤ 1 → 0 ≤ A →
      (∀ y ∈ Y, |g y| ≤ A) → (∀ y ∈ Y, a.val * ‖y - x‖ ≤ r * u) →
      (∫ σ, (window z a Y g).positive.read 0 σ ^ 2 ∂ν.toMeasure) ≤ C * (A * u ^ (3 - d)) ^ 2 := by
  obtain ⟨C, hC, he⟩ := small_window_product_bound hν hS h 1 1 hd hd' hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [he] with a ha u x Y g A hu hu' hA hg hs
  have hx := ha (fun _ => u) (fun _ => x) (fun _ => Y) (fun _ y => |g y|)
    (fun _ => 0) (fun _ => A) (fun _ => hu) (fun _ => hu') (fun _ => hA)
    (fun _ y hy => (abs_abs _).trans_le (hg y hy)) (fun _ => hs)
  simpa only [Fin.prod_univ_one, mul_one, sq_abs, window, read, positive, abs_mul,
    abs_of_pos (pow_pos a.property 3), abs_of_pos (z a).property] using hx

theorem pair_window_le {X Y : Leg} {C p q : ℝ}
    (hC : 0 ≤ C) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : (∫ σ, X.positive.read 0 σ ^ 2 ∂ν.toMeasure) ≤ C * p ^ 2)
    (hy : (∫ σ, Y.positive.read 0 σ ^ 2 ∂ν.toMeasure) ≤ C * q ^ 2) :
    pair ν X Y ≤ C * (p * q) := by
  have hs := Infrared.integral_product_sq_le ν
    (X.positive.continuous_read 0) (Y.positive.continuous_read 0)
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (mul_nonneg hp hq))
  exact (hs.trans (mul_le_mul hy hx (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg hC (sq_nonneg _)))).trans_eq (by ring)

end SmallWindow.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
