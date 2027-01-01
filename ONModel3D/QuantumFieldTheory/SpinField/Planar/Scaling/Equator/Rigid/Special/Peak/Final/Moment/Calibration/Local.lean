module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select the smaller of the mark separation and the distance to the source. If the annular estimate has not started, its lower cutoff costs at most four powers of the amplitude. -/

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
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}

def bound (S : Shell ν B G) (b U δ T W : ℝ) :=
  max (T*W^3) (totalCost S b U δ + S.P.A)

theorem paid (h : Fee.Stage F S w M a q p D l b U δ) (hf : PositiveSource f B)
    (hh : 1 ≤ H) (hc : |F.correction 1 z ω| ≤ H*a) (hv : v ∈ Icc l w.u)
    (hd : Decay S.σ A c f) (ha : 1 ≤ A)
    (hk : 10^10 ≤ k) (h₁ : k ≤ 4*w.L) (ht : 1 ≤ T) (hl : Fee.bound S b A ≤ T*A)
    (hw : 10^10 ≤ W) (hg : ∀ r ≥ W, G.cost*10^33 ≤ r^δ) :
    let r := min k (depth (F.position z-c))
    Paid (F.region z (k/10^7)) (F.site f) (leg F a v z f ω)
      (bound S b U δ T W*A^4*H*r^(-3+2*δ)) := by
  intro r
  have hw' : 1 ≤ W := by linarith only [hw]
  have hr : 1 ≤ r := le_min (by linarith only [hk]) (le_add_of_nonneg_right (norm_nonneg _))
  have hA := zero_lt_one.trans_le ha
  have hH := zero_lt_one.trans_le hh
  have ht' := zero_lt_one.trans_le ht
  have hw₀ := zero_lt_one.trans_le hw'
  have hp := zero_lt_one.trans_le hr
  rcases le_or_gt r (W*A) with hs|hs
  · refine (narrow h hf hh hc hv hk hd ha hl).mono
      ((small_radius ha ht hw' hh hr hs h.margin.1).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) hH.le) (by positivity)
  have he := (le_mul_of_one_le_right hw₀.le ha).trans hs.le
  have he' := (mul_le_mul_of_nonneg_right (by linarith only [hw] : 32 ≤ W) hA.le).trans hs.le
  have hu : r ≤ k := min_le_left ..
  have hy := wide h hf hh hc hv (hw.trans he) (hu.trans (by linarith only [h₁,hk]))
    (hg r he) (dose hd ha hr he' (min_le_right ..))
  refine (hy.extend (F.region_mono _ (div_le_div_of_nonneg_right hu (by norm_num)))).mono ?_
  have hx : 0 ≤ bound S b U δ T W := le_trans (by positivity) (le_max_left ..)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_mul_of_one_le_right hx (one_le_pow₀ ha))) hH.le) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
