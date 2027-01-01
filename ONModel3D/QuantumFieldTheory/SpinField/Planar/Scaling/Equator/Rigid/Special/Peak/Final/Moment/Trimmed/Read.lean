module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The marked part has the same summable powers as the affine
part. Bounded test coefficients may be restored homogeneously. -/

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

def paidTotal (Z A : ℝ) := 27*9^3*12*Z+2*A+2

theorem paidTotal_pos (hZ : 0 < Z) (hA : 0 < H) : 0 < paidTotal Z H := by
  unfold paidTotal
  positivity

variable (h : Pair F Y w M a q p C l H U D E K ℓ Z (order k m) f f' g ω)
include h

theorem active (hj : ∀ z, |J z| ≤ 1) (he : Endpoint.Active mode)
    (ht : Long F w a f ω U α) (hα : 0 < α) (hk : (2*m:ℕ) ≤ (k:ℝ)*Y.η)
    (hk' : (2*m:ℕ) ≤ (k:ℝ)*α) (i : Fin 3) :
    |Endpoint.read F w a f ω J i mode - Endpoint.read F (shrink w ℓ) a f' ω J i mode| ≤
      paidTotal Z (Inward.amount Y)*U^74*(ℓ^(2*m))⁻¹ := by
  have hl : 1 ≤ ℓ := by linarith only [h.radius]
  have hu := unit h
  have hp := zero_lt_one.trans_le hu
  have hv := length_pos h
  have ha := Inward.amount_pos Y
  have hr := le_mul_of_one_le_right hp.le (one_le_pow₀ hl (n := k))
  refine (marked h hr hj he ht i).trans ?_
  rw [cost_eq hl,paidTotal]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hu (by decide : 37 ≤ 74)) ha.le)
    (tail hu hl Y.small.1 hk) (by positivity) (by positivity)
  have h₂ := mul_le_mul (le_self_pow₀ hu (by decide : (74:ℕ) ≠ 0))
    (tail hu hl hα hk') (by positivity) (by positivity)
  linarith only [h₁,h₂]

omit h in
theorem scale_read (hb : 0 < e) (w : Window) (f : Point 2 → ℝ) (mode : Endpoint.Mode) :
    Endpoint.read F w a f ω (fun z => J z/e) i mode =
      Endpoint.read F w a f ω J i mode/e := by
  rw [Endpoint.read,Endpoint.read,Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ => ?_
  field_simp

theorem restore (hj : ∀ z, |J z| ≤ U^13) (he : Endpoint.Active mode)
    (ht : Long F w a f ω U α) (hα : 0 < α) (hk : (2*m:ℕ) ≤ (k:ℝ)*Y.η)
    (hk' : (2*m:ℕ) ≤ (k:ℝ)*α) (i : Fin 3) :
    |Endpoint.read F w a f ω J i mode - Endpoint.read F (shrink w ℓ) a f' ω J i mode| ≤
      paidTotal Z (Inward.amount Y)*U^87/ℓ^m := by
  have hu := zero_lt_one.trans_le (unit h)
  have hp := pow_pos hu 13
  have hl : 1 ≤ ℓ := by linarith only [h.radius]
  have h₀ : ∀ z, |J z/U^13| ≤ 1 := by
    intro z
    rw [abs_div,abs_of_pos hp]
    exact div_le_one_of_le₀ (hj z) hp.le
  have he' := active h h₀ he ht hα hk hk' i
  rw [scale_read hp,scale_read hp,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp] at he'
  have ha := paidTotal_pos h.positive (Inward.amount_pos Y)
  refine he'.trans ?_
  have hv := inv_le_inv₀ (pow_pos (length_pos h) (2*m)) (pow_pos (length_pos h) m)
  rw [div_eq_mul_inv]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (hv.mpr (pow_le_pow_right₀ hl (by omega))) (by positivity))
  ring

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
