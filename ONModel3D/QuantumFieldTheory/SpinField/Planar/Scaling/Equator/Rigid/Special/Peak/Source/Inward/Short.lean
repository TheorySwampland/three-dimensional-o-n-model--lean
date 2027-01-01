module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Guard.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Perturb.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A short multiplier has zero exterior tail. The exchange bound
controls the real weighted perturbation without any loss in its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)
open Moment.Trial (Envelope Tails schedule)
open Guard (Scope)

variable {F : Frame} {w : Window} {f g ω b : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v B C M q p l H U D E K R η : ℝ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {n : ℕ}

def Short (F : Frame) (J : Site → ℝ) (R : ℝ) :=
  ∀ z, J z ≠ 0 → ‖F.position z‖ ≤ R⁻¹

theorem Short.early (h : Short F J R) : Trim.early F R⁻¹ J = J := by
  funext z
  unfold Trim.early
  split
  · rfl
  next he => exact (not_ne_iff.mp (mt (h z) he)).symm

theorem Short.tail (h : Short F J R) (hu : 1 ≤ U) (hr : U ≤ R) (he : 0 ≤ E) :
    Tails F w a f ω g J i U E η := by
  intro X hx t _
  have hu' := hu.trans hx
  have hi := (inv_le_one_of_one_le₀ (hu.trans hr)).trans hu'
  have hh : Trim.late F X J = 0 := by
    funext z
    unfold Trim.late
    split
    next hz => exact not_ne_iff.mp (mt (h z) (hi.trans_lt hz).not_ge)
    rfl
  simp only [hh,reading,Pi.zero_apply,zero_mul,Finset.sum_const_zero,abs_zero]
  exact mul_nonneg he (rpow_nonneg (zero_le_one.trans hu') _)

theorem small (h : Scope F Y w M a q p C l H U D E K f g ω)
    (hm : Source.Expansion.Series (4*K) (partition F f g))
    (hj : Suitable F 1 c J) (hr : U ≤ R) (hs : Short F J R)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (i : Fin 3) :
    |weighted F w a f ω J i g t| ≤ U^32 * R^(-Y.η) := by
  have hU := h.resources
  have hu := hU.inner.one
  have hp := (show 100 ≤ U by linarith only [hU.base]).trans hr
  have he := Trial.early h.packet h.pos h.data (h.length U le_rfl) hu le_rfl
    (hU.regular.trans (le_self_pow₀ hu (by norm_num))) hj h.exchange hU.inner.nonneg
    hm hp (hU.margin.trans hr) ht i
  rw [hs.early,← Trim.formula] at he
  exact he.trans (mul_le_mul_of_nonneg_right hU.inner_price
    (rpow_nonneg (zero_le_one.trans (hu.trans hr)) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward
end
