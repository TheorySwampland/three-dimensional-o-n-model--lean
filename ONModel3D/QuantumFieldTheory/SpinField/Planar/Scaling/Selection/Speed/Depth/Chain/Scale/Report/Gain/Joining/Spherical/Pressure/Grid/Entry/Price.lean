module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Store
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the actual price of every support before summing. In the
quadratic singleton bound the unused second factor is at least one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (mirror mirror_twice)
open Pressure.Convolution (Carried lift reversal reversal_lift)
open Reflected (reflect)
open Polarity (neg)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u s r δ B : ℝ}
    {n : ℕ} {A : ℝ}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (T : U →L[ℝ] U) (f : Finset (Cell n) → (Cell n → U) → N Graph)

set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 150000

local notation "turn" => Orientation.low n U
local notation "σ" => Projection.bundle (fun _ : Cell n => T)
local notation "X" => (Cell n → U)
local notation "θ" => (1/(n:ℝ))

open Pressure.Geometry (active)
open Grid.Orbit (mirror_live mirror_card spatial spatial_at)
open Slot (Mass)
open Grid.Actual (enter enter_read enter_mem enter_turn enter_spin)
open Chamber (each each_at)
open Coupling (spin compatible Natural)

variable (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (ha : 0 ≤ A) (b : ℕ) (p : ℝ) (k : ℕ)
local notation "W" => Spherical.Projection.Carrier.Common (Mass F' u)
local notation "fee₀" => Price.weight b p (4*k)

local notation "V₀" => store T f S P ha b p k
variable {D K : ℝ}

open Real (exp)
open Pressure.Geometry (active)

def charge (b : ℕ) (p : ℝ) (k : ℕ) (D : ℝ) :=
  D * (exp (4*k:ℝ) * (b:ℝ)^p)

theorem price_estimate (hb : 1 ≤ b) (hp : 0 ≤ p) (hD : 1 ≤ D) (m : ℕ) :
    D * (fee₀) m ≤ charge b p k D ^ max 2 m := by
  have he : 1 ≤ exp (4*k:ℝ) := Real.one_le_exp (by positivity)
  have hk : 1 ≤ (b:ℝ)^p := Real.one_le_rpow (by exact_mod_cast hb) hp
  have hl : 1 ≤ max 2 m := by omega
  rw [Price.weight,mul_comm (4*(k:ℝ)),Real.exp_natCast_mul,charge,mul_pow,mul_pow]
  exact mul_le_mul (le_self_pow₀ hD (by omega))
    (mul_le_mul (pow_le_pow_right₀ he (le_max_right ..))
      ((Price.upper (by exact_mod_cast hb) hp _).trans (le_self_pow₀ hk (by omega)))
      (by rw [Price.extra]; split <;> positivity) (by positivity))
      (by rw [Price.extra]; split <;> positivity) (by positivity)

theorem payment (h : ∀ y, ‖T y‖ = ‖y‖)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (hD : 1 ≤ D)
    (hP : ∀ j, 1 + ‖S‖*‖P j‖ ≤ D)
    (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hf : ∀ j ∈ active n A ha, ∀ y, ‖y‖ ≤ r → ‖f j y‖ ≤ (K*r)^max 2 j.card)
    (hi : i ∈ active n A ha) {x : X} (hx : ‖x‖ ≤ r) :
    ‖Record.coordinate i ((V₀) x)‖ ≤ (charge b p k D*K*r)^max 2 i.card := by
  rw [coordinate T f S P ha b p k hi,mul_assoc,mul_pow]
  have hn := (Actual.enter_bound S P i).trans (hP i)
  refine ((enter S P i).le_of_opNorm_le hn _).trans ?_
  have hw : 0 ≤ (fee₀) i.card := by
    rw [Price.weight,Price.extra]
    split <;> positivity
  rw [norm_smul,Real.norm_of_nonneg hw,← mul_assoc]
  have hd := zero_le_one.trans hD
  exact (mul_le_mul_of_nonneg_left
    (norm T f h (fun j => (K*r)^max 2 j) hf hi hx) (mul_nonneg hd hw)).trans
    (mul_le_mul_of_nonneg_right (price_estimate b p k hb hp hD _)
      (pow_nonneg (mul_nonneg hK hr) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
