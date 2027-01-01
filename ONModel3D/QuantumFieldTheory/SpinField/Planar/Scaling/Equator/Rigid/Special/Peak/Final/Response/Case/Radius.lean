module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Response
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common radius dominates the remote threshold and all the length
bounds on the full window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}


def exponent (n : ℕ) := 40*(index n+4)

theorem exponent_one (n : ℕ) : 1 ≤ exponent n := by
  unfold exponent index
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) n]

def distancePower (T : Design ν G) := T.P * exponent T.n

theorem distance_one (T : Design ν G) : 1 ≤ distancePower T :=
  one_le_mul_of_one_le_of_one_le T.cost (exponent_one _)

theorem radius_order (hr : ρ ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L)
    (x c : Point 2) (hu : 1 ≤ U) (hp : 1 ≤ P) :
    U ≤ radiusCost U P ρ L c x ∧ depth c ≤ radiusCost U P ρ L c x ∧
      ρ⁻¹ ≤ radiusCost U P ρ L c x := by
  have hh : 1 ≤ ρ⁻¹ := (one_le_inv₀ hr.1).mpr hr.2
  have hx := depth_one x
  have hc := depth_one c
  have hw := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hh hx) hl
  have ha := one_le_mul_of_one_le_of_one_le hw hc
  have he := (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le ha hp)
  have hf := he.trans (le_mul_of_one_le_left (zero_le_one.trans (ha.trans he)) hu)
  exact ⟨le_mul_of_one_le_right (zero_le_one.trans hu) (ha.trans he),
    (le_mul_of_one_le_left (depth_pos _).le hw).trans hf,
    ((le_mul_of_one_le_right (zero_le_one.trans hh) hx).trans
      ((le_mul_of_one_le_right (by positivity) hl).trans
        (le_mul_of_one_le_right (zero_le_one.trans hw) hc))).trans hf⟩

theorem radius_identity (X : Choice T m p C) (hr : ρ ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L)
    (c x : Point 2) :
    radiusCost X.Z T.P ρ L c x ^ exponent T.n =
      X.Z ^ exponent T.n * L^distancePower T *
        exp (distancePower T * Balance.profile ρ c x) := by
  have hu := zero_le_one.trans X.unit
  have hh := hr.1
  have hL := zero_lt_one.trans_le hl
  have hc := depth_pos c
  have hx := depth_pos x
  rw [radiusCost,mul_rpow hu (by positivity),← rpow_mul (by positivity),distancePower,
    rpow_def_of_pos (show 0 < ρ⁻¹*depth x*L*depth c by positivity),log_mul
      (by positivity) hc.ne',log_mul (by positivity) hL.ne',log_mul (by positivity) hx.ne',
    log_inv,rpow_def_of_pos hL,mul_assoc,← exp_add,Balance.profile]
  ring_nf

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
