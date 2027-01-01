module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the near pair and the separated tails of the marked
observables before restoring the two drift factors. -/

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

def Long (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (U α : ℝ) :=
  ∀ R ≥ U, ∀ mode : Endpoint.Mode, ∀ J : Site → ℝ, (∀ z, |J z| ≤ 1) →
    ∀ i, |Endpoint.read F w a f ω (Trim.late F R J) i mode| ≤ U*R^(-α)

theorem far_zero (h : Screened F w f f' g ℓ Z j) (hi : w.a ≤ ‖F.position z‖)
    (hz : ℓ < ‖F.position z‖) :
    1 ≤ Z/ℓ^j ∨ Shelter.Split F z f' f (radius F z) (Z/ℓ^j) := by
  rcases both_far h hi hz with hh|⟨_,hh⟩
  · exact Or.inl hh
  have hv := hh 0 ⟨le_rfl,zero_le_one⟩
  rw [affine,affine,zero_smul,add_zero,add_zero] at hv
  exact Or.inr hv

variable (h : Pair F Y w M a q p C l H U D E K ℓ Z j f f' g ω)
include h

theorem marked (hr : U ≤ R) (hj : ∀ z, |J z| ≤ 1) (he : Endpoint.Active mode)
    (ht : Long F w a f ω U α) (i : Fin 3) :
    |Endpoint.read F w a f ω J i mode - Endpoint.read F (shrink w ℓ) a f' ω J i mode| ≤
      27*9^3*R^4*(3*allowance R Z ℓ j)+2*(Inward.amount Y*U^37*R^(-Y.η))+2*(U*R^(-α)) := by
  have hu := unit h
  have hR := hu.trans hr
  have hp := zero_lt_one.trans_le hR
  have hU := zero_lt_one.trans_le hu
  have hl := length_pos h
  have hZ := h.positive
  have h₀ := one_le_exp (h.long.packet.depth.trans h.long.packet.time)
  have h₁ := ht R hr mode J hj i
  rw [late_eq] at h₁
  rw [read_eq,read_eq]
  refine cancel_three hl h.upper (one_le_mul_of_one_le_of_one_le hR h₀) hR
    (show 0 ≤ allowance R Z ℓ j by unfold allowance; positivity) ?_ ?_ ?_
    (early_estimate h.long hr hj he i) (early_estimate h.short hr hj he i) h₁ ?_
  · intro z hz hs
    have hu' := h.long.active hr hz
    rw [tested,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hj _)).trans (mark_far hu' hz.2.1.le hl hZ
      ((far_zero h.support hu'.inner hs).imp_right fun hh => hh.2) mode)
  · intro z hz hs
    have hu' := h.short.active hr hz
    rw [tested,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hj _)).trans (mark_far hu' hz.2.1.le hl hZ
      ((far_zero h.support hu'.inner hs).imp_right fun hh => hh.1) mode)
  · intro z hz hs
    rw [tested,tested,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hj _)).trans
      (mark_close (h.long.active hr hz) (twin h hr hz hs) hz.2.1.le hl hZ h.support mode)
  rw [compact_late (h.large.trans hr) hl,abs_zero]
  positivity

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
