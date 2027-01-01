module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the estimate at the common separation to the depth of the source center. The exponent is chosen before the size of the comparison constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}
variable {a p α δ t E T U V H : ℝ}
open Asymmetric (vacuum)
open Source.Expansion renaming raw → rawValue
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Tail.Remove (Observer Watch)
open Source.Lattice (siteAt)
open Asymmetric (Decay)
variable {G : Primitive.Control} {S : Shell F.ν B G} {l q m σ : ℝ}
    {ω : Point 2 → ℝ} {c : Point 2}

variable {Q V₀ : ℝ}

def degree (C Q : ℝ) := C + 2 + Q * 8

theorem degree_one (hc : 1 ≤ C) (hq : 1 ≤ Q) : 1 ≤ degree C Q := by
  unfold degree
  linarith

theorem common (ha : 1 ≤ A) (_hc : 1 ≤ C) (hq : 1 ≤ Q) (hu : 1 ≤ U)
    (hv : 0 ≤ V) (hk : V*32^C*U ≤ K) (hd : K*A^(degree C Q) ≤ R) :
    V*(32*A)^C ≤ R/(U*A^Q) := by
  have hp := zero_lt_one.trans_le ha
  have ht := zero_lt_one.trans_le hu
  rw [le_div_iff₀ (by positivity : 0 < U*A^Q),mul_rpow (by norm_num) hp.le]
  have hj := mul_le_mul_of_nonneg_right hk (show 0 ≤ A^(C+Q) by positivity)
  have he := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le ha (show C+Q ≤ degree C Q by unfold degree; linarith only [hq]))
    ((show 0 ≤ V*32^C*U by positivity).trans hk)
  refine le_trans ?_ (hj.trans (he.trans hd))
  rw [rpow_add hp]
  exact le_of_eq (by ring)

theorem convert_bound (ha : 1 ≤ A) (hq : 1 ≤ Q) (hu : 1 ≤ U)
    (hr : 0 < R) (hd : δ ≤ 1/30) (hv : 0 ≤ V)
    (hk : V*32^(C+2)*U^(8:ℝ) ≤ K) :
    V*(32*A)^(C+2)*a^2*H^2*(R/(U*A^Q))^(-7-δ) ≤
      K*A^(degree C Q)*a^2*H^2*R^(-7-δ) := by
  have hp := zero_lt_one.trans_le ha
  have ht := zero_lt_one.trans_le hu
  have he := one_le_mul_of_one_le_of_one_le hu
    (one_le_rpow ha (zero_le_one.trans hq))
  have hj : (U*A^Q)^(-(-7-δ)) ≤ (U*A^Q)^(8:ℝ) :=
    rpow_le_rpow_of_exponent_le he (by linarith only [hd])
  have hi := mul_le_mul_of_nonneg_left hj (show 0 ≤ V*(32*A)^(C+2)*a^2*H^2*R^(-7-δ)
    by positivity)
  have hm := mul_le_mul_of_nonneg_right hk (show 0 ≤ A^(degree C Q)*a^2*H^2*R^(-7-δ)
    by positivity)
  rw [div_rpow hr.le (zero_le_one.trans he),div_eq_mul_inv,← rpow_neg (zero_le_one.trans he)]
  refine le_trans ?_ (hi.trans (le_trans ?_ (hm.trans_eq ?_)))
  · exact le_of_eq (by ring)
  · rw [mul_rpow (by norm_num : (0:ℝ) ≤ 32) hp.le,mul_rpow ht.le (by positivity),
      ← rpow_mul hp.le,degree,rpow_add hp (C+2)]
    exact le_of_eq (by ring)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
