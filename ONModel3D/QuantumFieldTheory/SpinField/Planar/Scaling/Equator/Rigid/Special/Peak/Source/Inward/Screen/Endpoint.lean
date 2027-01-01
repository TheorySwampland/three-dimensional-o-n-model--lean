module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Screen.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Screen.Mark
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the marked endpoint with the same power of the visit
budget as the interpolated derivative. -/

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

variable (h : WindowData F Y w M a q p C l H U D E K f g ω W Z (order k m) x c J)
    (hZ : 0 < Z)
include h hZ

theorem endpoint (n : ℕ) (hx : depth x ≤ U) (hB : B ≤ U) (hb : Test 1 x b)
    (hd : ∀ y, dist y x ≤ 1 → |Source.Insertion.drift F.ν (F.t+ω y)/a| ≤ U)
    (i : Fin 3) :
    |Moment.endpoint F w a f ω b J i| ≤ 27*9^3*Z*U^(power n)/W^m := by
  have hu := h.scope.resources.inner.one
  have hw := one h
  have hp := zero_lt_one.trans_le hu
  have ht := zero_lt_one.trans_le hw
  rw [endpoint_eq h hb hx]
  refine (Trim.integrate (range h le_rfl) (weight_bound h)
    (by positivity : 0 ≤ U^2 * ((Z/W^(order k m))*(U^34)^2))
      (fun z hz => marked_bound h hZ hB hb hd hz)).trans ?_
  have he : m ≤ order k m := by unfold order; omega
  refine le_trans (le_of_eq ?_) (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (high n)) (by positivity))
      (by positivity) (pow_le_pow_right₀ hw he))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward.Screen
end
