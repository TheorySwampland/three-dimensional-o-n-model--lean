module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Select the storage charge before the block ratio. The post-selection
constants can depend on that ratio, but the first-derivative coefficient
and the working cell width threshold are uniform in every mesh level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 140000
open Real (exp)
open Filter
variable {γ : ℝ}

open Reference

def allowance (M : Model F) (b : ℕ) := max 1 ((b:ℝ)^M.exponent)

structure Charge (M : Model F) (b : ℕ) (ha : 0 ≤ A) (k : ℕ)
    (c D p δ γ L : ℝ) : Prop where
  scale : 4 ≤ b
  threshold : 16 ≤ A
  room : A = 3*M.radius
  tick : 0 < k
  unit : 1 ≤ c
  minimum : 1 ≤ D
  power : 0 ≤ p
  decay : 0 ≤ γ
  reserve : M.exponent + γ ≤ p
  tail : (b:ℝ)^(M.exponent+γ) * exp (-(1/8*(b:ℝ))) ≤ 1
  grid : ∀ n > 0, ∀ hb : 0 < b, Geometry.Price n b ha hb k (M.toll A) δ
  limit : coefficient M A c D δ k * (b:ℝ)^3 + 1 ≤ L

theorem storage (M : Model F) (ha : 0 ≤ A) (K : ℕ) :
    ∃ k ≥ K, 0 < k ∧ ∃ δ ≥ (0:ℝ),
      ∀ᶠ b : ℕ in atTop, ∀ n > 0, ∀ hb : 0 < b, Geometry.Price n b ha hb k (M.toll A) δ := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2*(M.toll A+2))
  let k := max K (l+1)
  have hk : l < k := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
  have hp : 0 < k := (Nat.zero_le _).trans_lt hk
  have h : 8*(M.toll A+2) ≤ 4*(k:ℝ) := by
    linarith only [hl,Nat.cast_lt (α := ℝ) |>.mpr hk]
  exact ⟨k,le_max_left ..,hp,Geometry.price ha hp h⟩

theorem charge (ht : 16 ≤ A) (he : A = 3*M.radius) (hk : 0 < k) (hc : 1 ≤ c)
    (hd : 1 ≤ D) (hp : 0 ≤ p) (hg : 0 ≤ γ) (hr : M.exponent + γ ≤ p)
    (hf : ∀ᶠ b : ℕ in atTop, ∀ n > 0, ∀ hb : 0 < b,
      Geometry.Price n b ha hb k (M.toll A) δ) :
    ∀ᶠ b : ℕ in atTop, Charge M b ha k c D p δ γ
      (coefficient M A c D δ k * (b:ℝ)^3 + 1) := by
  have h₁ := tendsto_natCast_atTop_atTop.eventually
    (Spherical.Projection.Price.eventual (M.exponent+γ) (by norm_num : 0 < (1:ℝ)/8))
  filter_upwards [hf,h₁,eventually_ge_atTop 4] with b hb hx hb'
  exact ⟨hb',ht,he,hk,hc,hd,hp,hg,hr,by simpa only [neg_mul] using hx,hb,le_rfl⟩

namespace Charge

variable (h : Charge M b ha k c D p δ γ L)
include h

theorem positive : 0 < b := (by decide : 0 < 4).trans_le h.scale

theorem base : (1:ℝ) ≤ b := by exact_mod_cast h.positive

theorem slope : max 3 (15*D) ≤ L :=
  ((le_max_left _ _).trans (le_mul_of_one_le_right
    ((by norm_num : (0:ℝ) ≤ 3).trans (lower M A c D δ k)) (one_le_pow₀ h.base))).trans
      ((le_add_of_nonneg_right zero_le_one).trans h.limit)

theorem multiple_nonneg : 0 ≤ multiple c D (allowance M b) p δ b := by
  have hc := zero_le_one.trans h.unit
  have hd := zero_le_one.trans h.minimum
  have ht : 0 ≤ allowance M b := zero_le_one.trans (le_max_left ..)
  have hx := extra_pos h.base p h.minimum
  unfold multiple multiplier
  positivity

theorem linear [CompleteSpace E]
    (s : Step M E U n b ha k c D (allowance M b) p δ R Z 1 L C)
    (hh : ∀ i, ‖s.w.point i‖ ≤ D * (1 * exp (M.toll A) * 2)) :
    ‖s.combine.first‖ ≤ L-1 :=
  s.uniform h.decay h.reserve h.tail hh h.limit

end Charge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
