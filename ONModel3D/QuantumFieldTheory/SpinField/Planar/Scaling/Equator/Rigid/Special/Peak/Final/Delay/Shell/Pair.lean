module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Shell.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Exterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Place the annulus inside the positively driven ball,
with the outer site beyond its screening radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut cut_one)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window quadratic_lower scalePrice)
open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Source (quadratic quadratic_nonneg)
open scoped Topology

variable {x y : Point 2} {F : Frame} {w : Window} {n : ℕ}
    {σ L m M a b v d q l K H C r B : ℝ}

open Seam (Scheme Receiver width opening open_mem pointCost scaleFee growth k site drive_bound)
open Source.Strong (Placement)
open Equator.Quiet.Profile.Insertion (PositiveSource cut_zero)

variable {E : Scheme F.ν}

def Screen (F : Frame) (B C r L : ℝ) (n : ℕ) :=
  r ≤ L/16 → ∀ f, PositiveSource f B →
    (∀ y, ‖y‖ ≤ 6*(L/16)*1 → floor B ≤ f y) →
      Placement F 1 (L/16) (floor B) C (n+10) f

theorem fine (h : Receiver F w E a q M l v) : F.ρ ∈ Ioc (0:ℝ) (1/2) :=
  ⟨h.prepared.smooth,by
    linarith only [h.prepared.radius.trans h.prepared.room,h.prepared.small]⟩

theorem pair (h : Receiver F w E a q M l v)
    (hσ : 0 < σ) (hw : w.u ≤ opening E) (hL : 1 ≤ L) (hx : L ≤ ‖x‖)
    (h₀ : σ*L^2 ≤ 1) (hf : L ≤ w.f) (hc : 0 ≤ C) (hr : 1 ≤ r)
    (he : Screen F E.B C r L n) :
    F.Pairing (Single.field F w 0 σ 0) (site F (-x)) Seam.width Seam.width
      (bound C r E.data.N n/L^n) := by
  have hz := h.field hσ
  have hρ := (fine h).2
  have h₁ : 1 ≤ ‖-x‖ := by rw [norm_neg]; exact hL.trans hx
  rcases le_total (L/16) r with hu | hu
  · exact raise (h.pair hz (h.limit.trans (hw.trans (open_mem E).2))
      (h.separated hρ h₁)) (small E.data.separate (zero_lt_one.trans_le hL) hu _ _)
  have hd := hr.trans hu
  have hp := he hu _ hz (fun y hy => lower E.gain hσ h₀ hf hL
    (hy.trans (by linarith only [hL])))
  have ht : 2 ≤ exp F.t := by
    linarith only [h.prepared.large,mul_le_mul_of_nonneg_right hρ (exp_pos F.t).le]
  have hs : 8*(L/16) ≤ ‖F.position (site F (-x))‖ := by
    have hs := norm_le_norm_sub_add (-x) (F.position (site F (-x)))
    rw [norm_neg] at hs
    linarith only [hs,h.offset (-x),hρ,hL,hx]
  exact raise (hp.separate E.data.P.free hz (by unfold Seam.width; positivity)
    (by unfold Seam.width; norm_num) ht hd hs) (large hc hd _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell
end
