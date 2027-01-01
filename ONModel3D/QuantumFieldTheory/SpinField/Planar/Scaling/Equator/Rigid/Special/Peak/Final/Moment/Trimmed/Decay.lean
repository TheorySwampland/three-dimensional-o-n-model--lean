module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Change
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pay for an arbitrary power of the radius without raising the
loss in the original local budget. -/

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

def order (k m : ℕ) := 74*k + 2*m

def total (Z : ℝ) := 27*9^3*12*Z+6

theorem choice (hy : 0 < e) (hα : 0 < α) (m : ℕ) :
    ∃ k : ℕ, (2*m:ℕ) ≤ (k:ℝ)*e ∧ (2*m:ℕ) ≤ (k:ℝ)*α := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (((2*m:ℕ):ℝ)/e) (((2*m:ℕ):ℝ)/α))
  exact ⟨k,(div_le_iff₀ hy).mp ((le_max_left ..).trans hk.le),
    (div_le_iff₀ hα).mp ((le_max_right ..).trans hk.le)⟩

theorem tail (hU : 1 ≤ U) (hl : 1 ≤ ℓ) (hy : 0 < e)
    (hk : (2*m:ℕ) ≤ (k:ℝ)*e) :
    (U*ℓ^k)^(-e) ≤ (ℓ^(2*m))⁻¹ := by
  have hu := zero_lt_one.trans_le hU
  have hw := zero_lt_one.trans_le hl
  rw [rpow_neg (by positivity),inv_le_inv₀ (by positivity) (by positivity),
    mul_rpow hu.le (by positivity),← rpow_natCast ℓ (2*m),← rpow_natCast ℓ k,
    ← rpow_mul hw.le]
  exact (rpow_le_rpow_of_exponent_le hl hk).trans
    (le_mul_of_one_le_left (by positivity) (one_le_rpow hU hy.le))

theorem cost_eq (hl : 1 ≤ ℓ) (U Z : ℝ) (k m : ℕ) :
    27*9^3*(U*ℓ^k)^4*(3*allowance (U*ℓ^k) Z ℓ (order k m)) =
      27*9^3*12*Z*U^74*(ℓ^(2*m))⁻¹ := by
  have hp := zero_lt_one.trans_le hl
  rw [allowance,order,pow_add,mul_comm 74 k,pow_mul]
  field_simp
  ring

theorem decay (hU : 1 ≤ U) (hl : 1 ≤ ℓ) (hy : 0 < e) (hα : 0 < α)
    (hk : (2*m:ℕ) ≤ (k:ℝ)*e) (hk' : (2*m:ℕ) ≤ (k:ℝ)*α) :
    charge (U*ℓ^k) U Z ℓ e α (order k m) ≤ total Z*U^74*(ℓ^(2*m))⁻¹ := by
  have hu := zero_lt_one.trans_le hU
  have hv := zero_lt_one.trans_le hl
  rw [charge,cost_eq hl,total]
  have h₁ := mul_le_mul (pow_le_pow_right₀ hU (by decide : 26 ≤ 74))
    (tail hU hl hy hk) (by positivity) (by positivity)
  have h₂ := mul_le_mul (le_self_pow₀ hU (by decide : (74:ℕ) ≠ 0))
    (tail hU hl hα hk') (by positivity) (by positivity)
  linarith only [h₁,h₂]

theorem small_change (h : Pair F Y w M a q p C l H U D E K ℓ Z (order k m) f f' g ω)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (hs : Tails F w a f ω g 1 i U E α)
    (hα : 0 < α) (hk : (2*m:ℕ) ≤ (k:ℝ)*Y.η) (hk' : (2*m:ℕ) ≤ (k:ℝ)*α) :
    |change F w a f ω 1 i g t-change F (shrink w ℓ) a f' ω 1 i g t| ≤
      total Z*U^74*(ℓ^(2*m))⁻¹ := by
  have hl : 1 ≤ ℓ := by linarith only [h.radius]
  have hr := le_mul_of_one_le_right (zero_le_one.trans (unit h)) (one_le_pow₀ hl (n := k))
  exact (centered h hr ht hs).trans (decay (unit h) hl Y.small.1 hα hk hk')

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
