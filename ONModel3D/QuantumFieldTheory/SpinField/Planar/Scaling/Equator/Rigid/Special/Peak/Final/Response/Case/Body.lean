module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Wide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the length exponent separate from the fixed geometric exponent. -/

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


def spatialPower (T : Design ν G) := distancePower T+1
def lengthPower (T : Design ν G) (m : ℕ) := distancePower T + 6*m

theorem spatial_one (T : Design ν G) : 1 ≤ spatialPower T :=
  (distance_one T).trans (le_add_of_nonneg_right zero_le_one)

theorem length_one (T : Design ν G) (m : ℕ) : 1 ≤ lengthPower T m :=
  (distance_one T).trans (le_add_of_nonneg_right (by positivity))

def envelopeCost {T : Design ν G} (X : Choice T m p C) (D H : ℝ) :=
  amount m X.H D X.A T.K * (allowance 1 ^ 3)^m * (H^m * exp 1) *
    (200000*X.Z^exponent T.n)

theorem amount_pos (X : Choice T m p C) (hD : 1 ≤ D) :
    0 < amount m X.H D X.A T.K := by
  have hh := zero_lt_one.trans_le X.price
  have ho := zero_lt_one.trans_le (orders_one m)
  have ht := zero_lt_one.trans_le (tariff_one m (by linarith only [hD] : 1 ≤ D+1)
    X.large T.optic.price.1)
  unfold amount
  positivity

theorem envelope_pos (X : Choice T m p C) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    0 < envelopeCost X D H := by
  have he := amount_pos X hD
  have hh := zero_lt_one.trans_le hH
  have ht := zero_lt_one.trans_le (allowance_one (le_refl 1))
  have hp := zero_lt_one.trans_le X.unit
  unfold envelopeCost
  positivity

theorem envelope_bound (X : Choice T m p C) (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hr : ρ ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L) (a : ℝ) (c x : Point 2) :
    a^2 * amount m X.H D X.A T.K * ((allowance L)^3 * wave H ρ c x m)^m *
      arcCost T.n (radiusCost X.Z T.P ρ L c x) ≤
    a^2 * envelopeCost X D H * L^lengthPower T m *
      exp (spatialPower T * Balance.profile ρ c x) := by
  have hh := zero_lt_one.trans_le hH
  have ho := amount_pos X hD
  have hw := zero_lt_one.trans_le (wave_one hH hr c x m)
  have hW := zero_lt_one.trans_le (allowance_one hl)
  have hu := X.unit.trans (radius_order hr hl x c X.unit T.cost).1
  rw [mul_pow _ (wave H ρ c x m)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (wave_pow hH hr c x m) (by positivity))
    (by positivity)) (arcCost_bound T.n hu)
    (arcCost_nonneg _ hu) (by positivity)).trans_eq ?_
  rw [show (40:ℝ)*(index T.n+4) = exponent T.n from rfl,radius_identity X hr hl,
    envelopeCost,lengthPower,spatialPower,rpow_add (zero_lt_one.trans_le hl),
    show (6:ℝ)*m = ((6*m:ℕ):ℝ) by norm_cast,rpow_natCast,
    add_mul,one_mul,exp_add,show allowance L = allowance 1 * L^2 by unfold allowance; ring]
  ring

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
