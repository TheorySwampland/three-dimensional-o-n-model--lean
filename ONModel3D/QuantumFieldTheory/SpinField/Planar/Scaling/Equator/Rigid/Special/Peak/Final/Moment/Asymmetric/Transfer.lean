module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Powers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a large displacement the weight of the near remainder pays for
the change of unit. For a bounded displacement the threshold pays directly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

variable {h : Rule S}

namespace Chart

variable (x : Chart F h w M a q p D l ε f ω z c A β d R H u v)
include x

theorem regular_transfer (hv : 0 ≤ V) (hx : Enclosed F (unitSize d) z R f X V) :
    |F.mean f (X*masked F a R z f)| ≤ β*V*(price ε R*(R/unitSize d)^(-h.s)) := by
  have he := Asymmetric.mean (x.large_unit x.source le_rfl) S.P.free hx h.outer x.mesh x.enoughSpace
  have hp := zero_lt_one.trans_le h.L_pos
  have hc := zero_lt_one.trans_le h.cost
  have hm : h.L*h.C ≤ β := by linarith only [x.limit.remote,mul_pos hp hc]
  have hh := x.price_pos
  have hr := zero_lt_one.trans_le x.room
  exact he.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hv) (by positivity)))

theorem compensated (hv : 0 ≤ V)
    (hx : Enclosed F (unitSize d) z R f X (V*d^(-power ε))) :
    |F.mean f (X*masked F a R z f)| ≤ β^2*V*result ε R := by
  have hp := x.cost
  refine (x.regular_transfer (mul_nonneg hv (rpow_nonneg x.pos.le _)) hx).trans ?_
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left
    (x.restored_transfer x.excess.outer) (mul_nonneg hp.le hv)).trans_eq (by ring))

theorem plain (hd : d = β) (hx : Charged F f z X V R) :
    |F.mean f (X*masked F a R z f)| ≤ β^4*V*result ε R := by
  have hp := x.cost
  refine (x.regular_transfer hx.here.nonneg (enlarge hx x.scaled)).trans ?_
  exact (mul_le_mul_of_nonneg_left (x.small_unit hd x.excess.outer)
    (mul_nonneg hp.le hx.here.nonneg)).trans_eq (by ring)

theorem discounted (hv : 0 ≤ V) :
    (h.C+3)*h.K*V*fee ε β d*price ε R*(R/unitSize d)^(-h.t) ≤
      β^3*V*result ε R := by
  have hp := x.cost
  have hh := zero_lt_one.trans_le h.K_pos
  have hc := zero_lt_one.trans_le h.cost
  have hr := x.result_pos
  have hm := mul_le_mul x.limit.transfer (x.restored_transfer x.excess.transfer)
    (show 0 ≤ price ε R*(R/unitSize d)^(-h.t)*d^(-power ε) by
      have := x.price_pos
      have := x.pos
      have := zero_lt_one.trans_le x.room
      positivity) hp.le
  unfold fee
  exact (le_of_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_right hm (mul_nonneg hp.le hv)).trans_eq (by ring))

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
