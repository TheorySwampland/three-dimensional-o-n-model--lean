module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Cap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a compact scale interval all remaining polynomial losses can
be charged to the original length. -/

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

variable {τ : Rates} {σ μ : ℝ}


def gatePower (T : Design ν G) (m : ℕ) :=
  lengthPower T m + 2*spatialPower T

def gateFee {T : Design ν G} (X : Choice T m p C) (D H : ℝ) :=
  wideFee X D H * 48 * lengthPower T m

theorem gate_one (T : Design ν G) (m : ℕ) : 1 ≤ gatePower T m :=
  (length_one _ _).trans (le_add_of_nonneg_right
    (mul_nonneg zero_le_two (zero_le_one.trans (spatial_one _))))

theorem gate_pos (X : Choice T m p C) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    0 < gateFee X D H := by
  have hp := wide_pos X hD hH
  have hl := zero_lt_one.trans_le (length_one T m)
  unfold gateFee
  positivity

theorem gate_price (X : Choice T m p C) (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hB : B ∈ Icc (1/2:ℝ) 10) (hL : 1 ≤ L)
    (hℓ : 10^4 ≤ ℓ) (ht : ℓ^2 ≤ L) (hc : ‖c‖ ≤ ℓ/10^4) (hx : ‖x‖ ≤ ℓ/10^4)
    (a : ℝ) :
    Balance.measure a B 1 (wideFee X D H) L (lengthPower T m) *
        exp (spatialPower T*Balance.profile 1 c x) ≤
      gateFee X D H * a^2 * L^gatePower T m := by
  have hp := wide_pos X hD hH
  have hl := zero_lt_one.trans_le (length_one T m)
  have hb : 0 < B := by linarith only [hB.1]
  have hi : B⁻¹ ≤ 2 := (inv_le_comm₀ hb two_pos).mpr (by rw [← one_div]; exact hB.1)
  have hu : Balance.unit a B 1 ≤ a^2 * 48 := by
    rw [Balance.unit,rpow_one,rpow_neg_one,← inv_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul (pow_le_pow_left₀ (by positivity) hi 2)
      (add_le_add hB.2 hi) (by positivity) (by norm_num)).trans (by norm_num)) (sq_nonneg _)
  have h₀ := zero_lt_one.trans_le hL
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (bounds_short hℓ ht hc hx)
    (zero_le_one.trans (spatial_one T)))
  unfold Balance.measure
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu hp.le) (by positivity)) he (exp_pos _).le
    (by positivity)).trans_eq ?_
  rw [gateFee,gatePower,rpow_add h₀,rpow_def_of_pos h₀ (2*spatialPower T)]
  ring_nf

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
