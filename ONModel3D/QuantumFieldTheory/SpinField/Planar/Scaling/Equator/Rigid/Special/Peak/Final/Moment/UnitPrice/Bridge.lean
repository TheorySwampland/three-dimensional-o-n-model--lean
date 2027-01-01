module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep the interpolation cost independent of the test and the particular sampling interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {κ γ ζ : ℝ}

def terms (n : ℕ) : ℝ := (53+14*n:ℕ)
def order (n : ℕ) := 32*(terms n + 4) + 2
def exponent (n : ℕ) (η α : ℝ) := (terms n + 4) / min η α

theorem degree (n : ℕ) : 0 < terms n := by
  unfold terms
  positivity

theorem order_pos (n : ℕ) : 0 < order n := by
  have := degree n
  unfold order
  positivity

theorem exponent_pos (n : ℕ) (hσ : 0 < σ) (hα : 0 < α) : 0 < exponent n σ α :=
  div_pos (by linarith only [degree n]) (lt_min hσ hα)

theorem allowance (hU : 2000 ≤ U) (n : ℕ) :
    50000*(U^32)^(terms n+4) ≤ U^(order n) := by
  have hu : 0 < U := by linarith only [hU]
  have hv := pow_le_pow_left₀ (by norm_num : 0 ≤ (2000:ℝ)) hU 2
  have he : 50000 ≤ U^2 := le_trans (by norm_num) hv
  rw [order,rpow_add hu,rpow_mul hu.le]
  norm_num
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (mul_comm ..)

def Bridge {ν : Construction.Mesh.Grid.Law} (S : Shell ν B G) (n : ℕ) (α γ ζ : ℝ) :=
  Transfer (exponent n S.η α) (order n) γ (1+4*S.P.C^2) ζ

theorem bridge (S : Shell ν B G) (n : ℕ) (hα : 0 < α) (hg : γ ∈ Ioc (0:ℝ) 1) :
    ∃ ζ ≥ (1:ℝ), Bridge S n α γ ζ :=
  transfer (exponent_pos n S.small.1 hα) (order_pos n).le hg
    (le_add_of_nonneg_right (by positivity))

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
