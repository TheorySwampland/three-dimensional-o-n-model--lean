module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The smaller of the marked distances is a summable radial weight. On swapping the two marks the product of distances changes by at most a factor of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}

variable {k : ℝ}

def radial (D d k δ : ℝ) := D^(-3-δ)*(min k d)^(-3-δ)

theorem radial_le (hD : 1 ≤ D) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    radial D d k δ ≤ price D d k δ := by
  have hp := zero_lt_one.trans_le hD
  have hq := zero_lt_one.trans_le hd
  have hr := zero_lt_one.trans_le hk
  unfold radial price
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total k d with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_left (by positivity)
  rw [min_eq_right h]
  exact le_add_of_nonneg_right (by positivity)

theorem swap (hD : 1 ≤ D) (hd : 1 ≤ d) (hk : 1 ≤ k) (ht : D ≤ d+k)
    (hδ : δ ∈ Ioc (0:ℝ) (1/100)) :
    radial d D k δ ≤ 16 * price D d k δ := by
  have hp := zero_lt_one.trans_le hD
  have hq := zero_lt_one.trans_le hd
  have hr := zero_lt_one.trans_le hk
  have he : D*min k d ≤ 2*(d*min k D) := by
    rcases le_total k D with h|h
    · rw [min_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_right ht (le_min hr.le hq.le),
        mul_le_mul_of_nonneg_left (min_le_left k d) hq.le,
        mul_le_mul_of_nonneg_left (min_le_right k d) hr.le]
    rw [min_eq_right h]
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_right k d) hp.le,mul_pos hq hp]
  have hu := rpow_le_rpow_of_nonpos (show 0 < D*min k d/2 by positivity)
    ((div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr he)
    (show -3-δ ≤ 0 by linarith only [hδ.1])
  have hb : (2:ℝ)^(-(-3-δ)) ≤ 16 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith only [hδ.2] : -(-3-δ) ≤ 4)).trans (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (radial_le (δ := δ) hD hd hk)
    (by norm_num : (0:ℝ) ≤ 16))
  unfold radial
  rw [← mul_rpow hq.le (by positivity),← mul_rpow hp.le (by positivity)]
  rw [div_rpow (by positivity) (by norm_num),div_eq_mul_inv,
    ← rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (mul_comm ..))

theorem distance (c z : Point 2) : depth c ≤ depth (z-c) + ‖z‖ := by
  unfold depth
  have hh := norm_le_norm_sub_add c z
  rw [norm_sub_rev] at hh
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
