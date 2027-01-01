module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The gain in the source decay pays the spatial moment and the small loss in the leg estimate. The result is summable in either distance. -/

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

theorem close (hD : 1 ≤ D) (hd : 1 ≤ d) (hk : 1 ≤ k) (hδ : δ ∈ Ioc (0:ℝ) (1/100))
    (hv : 1 ≤ V) (hu : 0 ≤ U) (hh : 0 ≤ H)
    (hX : 0 ≤ X) (hl : k ≤ V*D) (hy : X ≤ U*H*(min k d)^(-3+2*δ)) :
    k*D^(-(17/4:ℝ))*X ≤ U*V^2*H*radial D d k δ := by
  let r := min k d
  have hp := zero_lt_one.trans_le hD
  have hq : 0 < r := zero_lt_one.trans_le (le_min hk hd)
  have ht := zero_lt_one.trans_le hv
  have h₀ := zero_lt_one.trans_le hk
  have he : r^(3*δ) ≤ V*D^(3*δ) := by
    have hx := rpow_le_rpow hq.le ((min_le_left _ _).trans hl)
      (show 0 ≤ 3*δ by linarith only [hδ.1])
    rw [mul_rpow ht.le hp.le] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right
      ((rpow_le_rpow_of_exponent_le hv (show 3*δ ≤ 1 by linarith only [hδ.2])).trans_eq
        (rpow_one _)) (by positivity))
  have hf := rpow_le_rpow_of_exponent_le hD
    (show 1+(-(17/4:ℝ))+3*δ ≤ -3-δ by linarith only [hδ.2])
  rw [rpow_add hp,rpow_add hp,rpow_one] at hf
  have hm := mul_le_mul_of_nonneg_left he (show
    0 ≤ V*D*D^(-(17/4:ℝ))*U*H*r^(-3-δ) by positivity)
  have hn := mul_le_mul_of_nonneg_left hf (show 0 ≤ U*V^2*H*r^(-3-δ) by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hl (by positivity))
    (show X ≤ U*H*r^(-3+2*δ) from hy) ?_ (by positivity)).trans ?_
  · exact hX
  rw [show -3+2*δ = -3-δ+3*δ by ring,rpow_add hq]
  refine le_trans ?_ (hm.trans (le_trans ?_ (hn.trans_eq ?_)))
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)
  change _ = U*V^2*H*(D^(-3-δ)*r^(-3-δ))
  ring

theorem far (hD : 1 ≤ D) (hd : 1 ≤ d) (hk : 1 ≤ k) (hδ : δ ∈ Ioc (0:ℝ) (1/100))
    (hv : 1 ≤ V) (hh : 0 ≤ H)
    (hy : X ≤ V*H*D^(1+10*δ)*k^(-4-8*δ)) :
    k*D^(-(17/4:ℝ))*X ≤ V*H*radial D d k δ := by
  have hp := zero_lt_one.trans_le hD
  have hq := zero_lt_one.trans_le hd
  have ht := zero_lt_one.trans_le hv
  have h₀ := zero_lt_one.trans_le hk
  have he := rpow_le_rpow_of_exponent_le hD
    (show -(17/4:ℝ)+(1+10*δ) ≤ -3-δ by linarith only [hδ.2])
  have hf := (rpow_le_rpow_of_exponent_le hk
    (show 1+(-4-8*δ) ≤ -3-δ by linarith only [hδ.1])).trans
      (rpow_le_rpow_of_nonpos (lt_min h₀ hq) (min_le_left ..) (by linarith only [hδ.1]))
  rw [rpow_add hp] at he
  rw [rpow_add h₀,rpow_one] at hf
  have hi := mul_le_mul_of_nonneg_left (mul_le_mul he hf (by positivity) (by positivity))
    (show 0 ≤ V*H by positivity)
  refine (mul_le_mul_of_nonneg_left hy (show 0 ≤ k*D^(-(17/4:ℝ)) by positivity)).trans
    (le_trans ?_ hi)
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
