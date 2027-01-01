module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.One
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Trade a fixed enlargement of the polynomial threshold for a
distance measured from the actual source center. -/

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

theorem relax (ha : 0 < a) (hH : 1 ≤ H) (hY : 1 ≤ V)
    (ht : 1 ≤ t) (hd : 1 ≤ d) (he : d ≤ 4*V*t) (hs : δ ∈ Ioc (0:ℝ) 1) :
    V*a*H*t^(-4-8*δ) ≤ 4^5*V^6*a*H*d^(-4-δ) := by
  have hv := zero_lt_one.trans_le hY
  have hh := zero_lt_one.trans_le hH
  have hp := zero_lt_one.trans_le ht
  have hf : 1 ≤ 4*V := by linarith only [hY]
  have hi := rpow_le_rpow_of_exponent_le ht (show -4-8*δ ≤ -4-δ by linarith only [hs.1])
  have hw := rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hd) he
    (by linarith only [hs.1] : -4-δ ≤ 0)
  rw [mul_rpow (by positivity) hp.le] at hw
  have hu : (4*V)^(4+δ) ≤ (4*V)^5 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hf (by push_cast; linarith only [hs.2])
  have hc := mul_le_mul hu hw (by positivity) (by positivity)
  rw [← mul_assoc,← rpow_add (by positivity : 0 < 4*V),
    show 4+δ+(-4-δ) = 0 by ring,rpow_zero,one_mul] at hc
  exact (mul_le_mul_of_nonneg_left (hi.trans hc)
    (by positivity : 0 ≤ V*a*H)).trans_eq (by ring)

theorem polynomial (K : ℝ) (hA : 1 ≤ A) (C : ℝ) :
    4^5*(K*A^C)^6 = (4^5*K^6)*A^(6*C) := by
  rw [mul_pow,← rpow_natCast (A^C),← rpow_mul (zero_le_one.trans hA)]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
