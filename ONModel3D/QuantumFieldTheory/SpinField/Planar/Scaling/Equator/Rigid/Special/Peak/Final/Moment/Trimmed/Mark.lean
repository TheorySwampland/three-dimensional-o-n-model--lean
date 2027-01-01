module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same exterior comparison works when either leg is marked
by a point observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

open Source.Cloud (leg)
open Source.Insertion (cov)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G}
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b t u : ℝ}

open Guard (Scope)
open Moment.Trial (Tails)

variable {mode : Endpoint.Mode}

theorem unshifted (h : Guard.Room F Y w M a q p C l H R f g ω z)
    (hd : R⁻¹ ≤ ‖F.position z‖) (mode : Endpoint.Mode) :
    Cost F w a R z f ω mode := by
  have hh := paid h (t := 0) ⟨le_rfl,zero_le_one⟩ hd mode
  rwa [affine,zero_smul,add_zero] at hh

theorem unshifted_bound (h : Guard.Room F Y w M a q p C l H R f g ω z)
    (hd : R⁻¹ ≤ ‖F.position z‖) (mode : Endpoint.Mode) :
    |single F w a f ω z mode| ≤ R^69 := by
  have hh := Trial.coupled h.packet h.inner (Trial.source_zero h.data)
  rw [Trial.hole,← mul_assoc,Y.ratio] at hh
  have hi := single_le (unshifted h hd mode) hh
  exact hi.trans ((mul_le_mul_of_nonneg_right h.budget.separate (sq_nonneg _)).trans_eq (by ring))

theorem screened_zero (h : Screened F w f f' g ℓ Z j) :
    1 ≤ Z/ℓ^j ∨ Protected F w f f' ℓ Z j := by
  rcases h with h|h
  · exact .inl h
  have hh := h 0 ⟨le_rfl,zero_le_one⟩
  rw [affine,affine,zero_smul,add_zero,add_zero] at hh
  exact .inr hh

theorem coarse (hr : 1 ≤ R) (h : 1 ≤ Z/ℓ^j) :
    R^69 ≤ allowance R Z ℓ j / 4 := by
  rw [allowance,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact (pow_le_pow_right₀ hr (by decide : 69 ≤ 70)).trans
    (le_mul_of_one_le_left (by positivity) h)

theorem mark_close (h : Guard.Room F Y w M a q p C l H R f g ω z)
    (h' : Guard.Room F Y (shrink w ℓ) M a q p C l H R f' g ω z)
    (hd : R⁻¹ ≤ ‖F.position z‖) (hl : 0 < ℓ) (hZ : 0 < Z)
    (he : Screened F w f f' g ℓ Z j) (mode : Endpoint.Mode) :
    |single F w a f ω z mode - single F (shrink w ℓ) a f' ω z mode| ≤ allowance R Z ℓ j := by
  have hr : 1 ≤ R := le_trans (by norm_num) h.budget.base
  have hp : 0 ≤ allowance R Z ℓ j := by unfold allowance; positivity
  rcases screened_zero he with hh|hh
  · refine (abs_sub ..).trans ((add_le_add (unshifted_bound h hd mode)
      (unshifted_bound h' hd mode)).trans ?_)
    linarith only [coarse hr hh,hp]
  obtain ⟨_,hu,hv⟩ := Guard.limits h.packet
  have hc := unshifted h hd mode
  have hc' := unshifted h' hd mode
  refine (joint_le hh hu hv h.inner hZ hc hc').trans ?_
  linarith only [radial hr hZ hl j,hp]

theorem mark_far (h : Guard.Room F Y w M a q p C l H R f g ω z)
    (hd : R⁻¹ ≤ ‖F.position z‖) (hl : 0 < ℓ) (hZ : 0 < Z)
    (he : 1 ≤ Z/ℓ^j ∨ F.Pairing f z (radius F z) (radius F z) (Z/ℓ^j))
    (mode : Endpoint.Mode) : |single F w a f ω z mode| ≤ allowance R Z ℓ j := by
  have hr : 1 ≤ R := le_trans (by norm_num) h.budget.base
  have hp : 0 ≤ allowance R Z ℓ j := by unfold allowance; positivity
  refine le_trans ?_ (div_le_self hp (by norm_num : (1:ℝ) ≤ 4))
  rcases he with he|he
  · exact (unshifted_bound h hd mode).trans (coarse hr he)
  exact (single_le (unshifted h hd mode) he).trans (radial hr hZ hl j)

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
