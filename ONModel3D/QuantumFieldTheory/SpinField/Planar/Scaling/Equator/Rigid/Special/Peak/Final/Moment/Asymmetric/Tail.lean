module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Light
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One comparison of powers applies to displaced annuli and to the
residual field around the core. -/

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

def strength (A L : ℝ) := A * L^(17/4:ℝ)

theorem strength_pos (ha : 1 ≤ A) (hl : 0 < L) : 0 < strength A L :=
  mul_pos (zero_lt_one.trans_le ha) (rpow_pos_of_pos hl _)

theorem height (hm : Decay σ A c f) (ha : 1 ≤ A) (hl : 0 < L) (ht : 0 < t)
    {y : Point 2} (he : t ≤ L * depth (y-c)) : f y ≤ strength A L*t^(-(17/4:ℝ)) := by
  have hp := div_pos ht hl
  refine (hm.size y).trans ((mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hp
    ((div_le_iff₀' hl).mpr he) (by norm_num : -(17/4:ℝ) ≤ 0)) (zero_le_one.trans ha)).trans_eq ?_)
  rw [div_rpow ht.le hl.le,div_eq_mul_inv,← rpow_neg hl.le,neg_neg]
  unfold strength
  ring

theorem volume (hm : Decay σ A c f) (ha : 1 ≤ A) (hl : 0 < L) (ht : 0 < t)
    {y : Point 2} (he : t ≤ L * depth (y-c)) :
    t^3*f y ≤ strength A L*t^(-5/4:ℝ) := by
  refine (mul_le_mul_of_nonneg_left (height hm ha hl ht he) (pow_nonneg ht.le 3)).trans_eq ?_
  rw [mul_left_comm,← rpow_natCast,← rpow_add ht]
  norm_num

theorem dilute (hm : Decay σ A c f) (ha : 1 ≤ A) (hb : 2*depth c ≤ B)
    (hh : strength A 2 * B^(-5/4:ℝ) ≤ H) : Light B H f := by
  have hc : 1 ≤ depth c := le_add_of_nonneg_right (norm_nonneg _)
  have hp : 0 < B := by linarith only [hc,hb]
  intro s hs y hy
  have h₁ := zero_lt_one.trans_le hs
  have h₂ := hb.trans (le_mul_of_one_le_right hp.le hs)
  have he : B*s ≤ 2*depth (y-c) := by
    unfold depth at *
    linarith only [norm_le_norm_sub_add y c,hy,h₂]
  have hi := volume hm ha two_pos (mul_pos hp h₁) he
  rw [mul_rpow hp.le h₁.le,← mul_assoc] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hh (by positivity))

theorem dilute_one {A : ℝ} (ha : 1 ≤ A) (hh : A ≤ t) : A*t^(-5/4:ℝ) ≤ 1 := by
  have ht := ha.trans hh
  have hp := zero_lt_one.trans_le ht
  have hv := rpow_le_rpow_of_exponent_le ht (by norm_num : (-5/4:ℝ) ≤ -1)
  rw [rpow_neg_one] at hv
  exact (mul_le_mul hh hv (by positivity) hp.le).trans_eq (mul_inv_cancel₀ hp.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
