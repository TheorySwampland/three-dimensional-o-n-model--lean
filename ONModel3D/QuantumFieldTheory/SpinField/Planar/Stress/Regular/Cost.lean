module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Power

/-!
# Cost of the conditional three-spin moment

A single half-width arm cancels one of the two marked magnetic units.
The two remaining arms are summed at the resolution available at the
integrated site. The comparison of magnetic units is made only once.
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

open Thermal.Dose (arm arm_nonneg)
open WallGate (Cost)

namespace SmallWindow

variable {C p : ℝ}

def closeSum (R : ℕ+) (x : Site) (Y : Finset Site) : ℝ :=
  ∑ y ∈ Y, armCost (closeRadius R.val (x - y)) ^ 2

theorem closeSum_nonneg (R : ℕ+) (x : Site) (Y : Finset Site) : 0 ≤ closeSum R x Y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem closeSum_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C)
    (hp : 2 * Δ < p) (hp' : p < 3) (L : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ R : ℕ+, ∀ x ∈ box R.val,
      ∀ Y ⊆ box (L * R.val), a.val * (R.val : ℝ) ≤ 1 →
      a.val ^ 3 * (z a).val ^ 2 * closeSum R x Y ≤ J * (a.val * (R.val : ℝ)) ^ (3 - p) := by
  have hp₀ : 0 < p := by linarith only [h.lower, hp]
  obtain ⟨A, hA, ha⟩ := arm_scale_bound hν hS h hC hc hp hp'
  obtain ⟨K, hK, hk⟩ := cutoff_power_sum hp₀ hp' L
  refine ⟨A * K, mul_pos hA hK, ?_⟩
  filter_upwards [ha] with a hu R x hx Y hY hr
  rw [mul_assoc A K]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk a R x hx Y hY) hA.le)
  rw [mul_left_comm A, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg a.property.le _)
  rw [closeSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => hu _ (le_trans ?_ hr)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cutoff_le R _)) a.property.le

private theorem combine {a q d t v H A F G J Z V : ℝ}
    (ha : 0 ≤ a) (ht : 0 < t) (hv : 0 < v) (hZ : 0 < Z)
    (hF : 0 < F) (hG : 0 < G) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hf : Z * H ≤ F) (hg : Z ≤ G * t ^ q * v)
    (hj : a ^ 3 * v ^ 2 * (A + V) ≤ J * t ^ (3 - (d + q))) :
    Z ^ 2 * (a ^ 3 * v) * (H * (A + V)) ≤ F * G * J * t ^ (3 - d) := by
  calc
    _ = (Z * H) * (Z * (a ^ 3 * v * (A + V))) := by ring
    _ ≤ F * (G * t ^ q * v * (a ^ 3 * v * (A + V))) :=
      mul_le_mul hf (mul_le_mul_of_nonneg_right hg (by positivity)) (by positivity) hF.le
    _ = (F * G * t ^ q) * (a ^ 3 * v ^ 2 * (A + V)) := by ring
    _ ≤ (F * G * t ^ q) * (J * t ^ (3 - (d + q))) :=
      mul_le_mul_of_nonneg_left hj (by positivity)
    _ = _ := by rw [mul_mul_mul_comm, ← Real.rpow_add ht, show q + (3 - (d + q)) = 3 - d by ring]

theorem conditional_cost_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C)
    {d : ℝ} (hd : Δ < d) (hd' : d < 1) (L : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ R : ℕ+, ∀ s ∈ box R.val,
      ∀ t ∈ box R.val, ∀ Y ⊆ box (L * R.val), a.val * (R.val : ℝ) ≤ 1 →
      (z (inverseWidth R)).val ^ 2 * (a.val ^ 3 * (z a).val) *
        (armCost (R.val / 2) * (closeSum R s Y + closeSum R t Y)) ≤
      J * (a.val * (R.val : ℝ)) ^ (3 - d) := by
  let q := (3 * Δ - d) / 2
  have hq : 0 ≤ q := by unfold q; linarith only [h.lower, hd']
  have hq' : q < Δ := by unfold q; linarith only [hd]
  obtain ⟨F, hF, hf⟩ := half_width_bound hν hS h hC hc
  obtain ⟨G, hG, hg⟩ := width_unit_bound hν hS h hq hq'
  obtain ⟨J, hJ, hj⟩ := closeSum_bound hν hS h hC hc (p := d + q)
    (by unfold q; linarith only [hd]) (by linarith only [hd', hq', h.upper]) L
  refine ⟨F * G * (J + J), by positivity, ?_⟩
  filter_upwards [hg, hj] with a hu hv R s hs t ht Y hY hr
  have ha := mul_pos a.property (show 0 < (R.val : ℝ) from Nat.cast_pos.mpr R.pos)
  refine combine a.property.le ha (z a).property (z (inverseWidth R)).property hF hG
    (closeSum_nonneg R s Y) (closeSum_nonneg R t Y) (hf R) (hu R hr) ?_
  rw [mul_add, add_mul]
  exact add_le_add (hv R s hs Y hY hr) (hv R t ht Y hY hr)

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
