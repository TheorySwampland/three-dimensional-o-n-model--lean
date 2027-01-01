module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Screen.Variation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A larger requested decay uses a higher screening order instead
of a higher power of the fixed visit constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward.Screen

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

open Source.Expansion (Series)
open Moment.Interpolate (Controlled)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {O : Set (FieldLaw 2)} {m k N j : ℕ} {W b₀ Z α A : ℝ} {z : Site}

def order (k m : ℕ) := k*72 + 2*m

def power (n : ℕ) := 32*(degree n+4)

theorem high (n : ℕ) : 74 ≤ power n := by unfold power degree; omega

theorem choose (hη : 0 < η) (hα : 0 < α) (m : ℕ) :
    ∃ k : ℕ, (2*m:ℕ) ≤ (k:ℝ)*η ∧ (2*m:ℕ) ≤ (k:ℝ)*α := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (((2*m:ℕ):ℝ)/η) (((2*m:ℕ):ℝ)/α))
  exact ⟨k,(div_le_iff₀ hη).mp ((le_max_left ..).trans hk.le),
    (div_le_iff₀ hα).mp ((le_max_right ..).trans hk.le)⟩

theorem tail (hU : 1 ≤ U) (hW : 1 ≤ W) (hη : 0 < η)
    (hk : (2*m:ℕ) ≤ (k:ℝ)*η) :
    (U*W^k)^(-η) ≤ (W^(2*m))⁻¹ := by
  have hu := zero_lt_one.trans_le hU
  have hw := zero_lt_one.trans_le hW
  rw [rpow_neg (by positivity),inv_le_inv₀ (by positivity) (by positivity),
    mul_rpow hu.le (by positivity),← rpow_natCast W (2*m),← rpow_natCast W k,
    ← rpow_mul hw.le]
  exact (rpow_le_rpow_of_exponent_le hW hk).trans
    (le_mul_of_one_le_left (by positivity) (one_le_rpow hU hη.le))

theorem middle (hW : 1 ≤ W) (U Z : ℝ) (k m : ℕ) :
    27*9^3*(U*W^k)^4*((Z/W^(order k m))*((U*W^k)^34)^2) =
      27*9^3*Z*U^72*(W^(2*m))⁻¹ := by
  have hp := zero_lt_one.trans_le hW
  rw [order,pow_add,pow_mul]
  field_simp

theorem amount (hu : 1 ≤ U) (hW : 1 ≤ W) (hη : 0 < η) (hα : 0 < α)
    (hk : (2*m:ℕ) ≤ (k:ℝ)*η) (ha : (2*m:ℕ) ≤ (k:ℝ)*α) :
    27*9^3*(U*W^k)^4*((Z/W^(order k m))*((U*W^k)^34)^2) +
        U^26*(U*W^k)^(-η) + 2*U*(U*W^k)^(-α) ≤
      (27*9^3*Z+3)*U^72*(W^(2*m))⁻¹ := by
  have hp := zero_lt_one.trans_le hu
  have hw := zero_lt_one.trans_le hW
  rw [middle hW]
  have h₁ := mul_le_mul (pow_le_pow_right₀ hu (by decide : 26 ≤ 72)) (tail hu hW hη hk)
    (by positivity) (by positivity)
  have h₂ := mul_le_mul (le_self_pow₀ hu (by decide : (72:ℕ) ≠ 0)) (tail hu hW hα ha)
    (by positivity) (by positivity)
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward.Screen
end
