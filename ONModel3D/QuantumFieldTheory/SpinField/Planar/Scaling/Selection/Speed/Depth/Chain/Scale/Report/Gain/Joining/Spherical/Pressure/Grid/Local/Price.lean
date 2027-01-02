module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Budget a quadratic perturbation on singletons and one small factor
per visited cell elsewhere. The smallness threshold is uniform in depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Spherical.Projection (Canvas height rate)
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => Body n ha W
local notation "X" => (Cell n → U)
local notation "read" => Record.coordinate (ha := ha) (G := W)
local notation "S" => active n A ha


variable {f : (Cell n → U) → Body n ha W}

open Filter
open scoped Topology

variable {K s e δ : ℝ}

def level (ξ₀ : ℝ) := reduce (reduce (reduce ξ₀))

def price (ξ₀ K : ℝ) := max K (K / level ξ₀)

theorem level_pos (hl : 0 < ξ₀) : 0 < level ξ₀ :=
  reduce_pos (reduce_pos (reduce_pos hl))

theorem price_nonneg (ξ₀ : ℝ) (hk : 0 ≤ K) : 0 ≤ price ξ₀ K :=
  hk.trans (le_max_left ..)

theorem pay (hl : 0 < ξ₀) (hk : 0 ≤ K) (hr : 0 ≤ r)
    (hp : price ξ₀ K*r ≤ 1) (m : ℕ) :
    (K*r)^(max 2 m) ≤ level ξ₀^m * (price ξ₀ K*r)^2 := by
  have h := level_pos hl
  have hq := price_nonneg ξ₀ hk
  have h₁ : K*r ≤ level ξ₀*(price ξ₀ K*r) := by
    rw [← mul_assoc,mul_comm (level ξ₀)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp (le_max_right ..)) hr
  have h₂ : K*r ≤ price ξ₀ K*r := mul_le_mul_of_nonneg_right (le_max_left ..) hr
  let k := max 2 m - m
  have he : m+k = max 2 m := Nat.add_sub_of_le (le_max_right ..)
  calc
    (K*r)^(max 2 m) = (K*r)^m * (K*r)^k := by rw [← pow_add,he]
    _ ≤ (level ξ₀*(price ξ₀ K*r))^m * (price ξ₀ K*r)^k :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _)
        (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc,← pow_add,he]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) hp (le_max_left ..)) (by positivity)

structure Budget (ha : 0 ≤ A) (ξ₀ K R C : ℝ) : Prop where
  sum : Summation ha ξ₀
  positive : 0 ≤ K
  radius : 0 < R
  room : price ξ₀ K*(5*R) ≤ 1
  fee : Small.fee R 1 ≤ C
  bound : 8*price ξ₀ K^2 ≤ C

theorem budgets (h : Summation ha ξ₀) (hk : 0 ≤ K) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ C in atTop, Budget ha ξ₀ K R C := by
  have ht : Tendsto (fun R => price ξ₀ K*(5*R)) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    have hh : Tendsto (fun R : ℝ => R) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using (hh.const_mul 5).const_mul (price ξ₀ K)
  filter_upwards [self_mem_nhdsWithin,ht.eventually_le_const zero_lt_one] with R hR hp
  filter_upwards [eventually_ge_atTop (Small.fee R 1),
    eventually_ge_atTop (8*price ξ₀ K^2)] with C hc he
  exact ⟨h,hk,hR,hp,hc,he⟩

def Paid (f : (Cell n → U) → Body n ha W) (K r : ℝ) : Prop :=
  ∀ i ∈ active n A ha, ∀ x, ‖x‖ ≤ r →
    ‖Record.coordinate i (f x)‖ ≤ (K*r)^max 2 i.card

omit [NormedSpace ℝ U] in
theorem Budget.small (h : Budget ha ξ₀ K R C)
    (hr : 0 ≤ r) (hs : r ≤ 5*R) (hf : Paid f K r) :
    Small f (level ξ₀) r ((price ξ₀ K*r)^2) := by
  have hp := (mul_le_mul_of_nonneg_left hs (price_nonneg ξ₀ h.positive)).trans h.room
  exact fun i hi x hx => (hf i hi x hx).trans (pay h.sum.1 h.positive hr hp i.card)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
