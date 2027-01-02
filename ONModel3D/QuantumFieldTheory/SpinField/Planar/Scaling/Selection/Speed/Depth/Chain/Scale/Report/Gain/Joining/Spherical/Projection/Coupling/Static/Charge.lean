module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix the singleton price before choosing a common large dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Static

open Filter
open Network Network.Flow
open Registration
open Pressure (Schedule Prefix Selected)
open Pressure.Grid.Orbit (Charge Budget coefficient)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {c D p δ γ σ : ℝ}
    {k b n : ℕ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

def width (M : Model F) := 3*M.radius

theorem width_nonneg (M : Model F) : 0 ≤ width M :=
  mul_nonneg (by norm_num) M.radius_pos.le

def slope (M : Model F) (b k : ℕ) (c D δ : ℝ) :=
  Pressure.Grid.Orbit.coefficient M (width M) c D δ k * (b:ℝ)^3 + 1

structure Ready (M : Model F) (b k : ℕ) (c D p δ γ σ : ℝ) : Prop where
  large : 1 < b
  charge : Charge M b (width_nonneg M) k c D p δ γ (slope M b k c D δ)
  select : ∀ r C N D' eps : ℝ, 0 < r → 0 ≤ C → 0 ≤ N → 0 < eps →
    ∃ (a : Schedule) (P : Prefix a), a.ε ≤ eps ∧
      Selected b 2 σ r (slope M b k c D δ) C N D' 1 0 a P

theorem storage (M : Model F) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∃ δ ≥ (0:ℝ),
      ∀ᶠ b : ℕ in atTop, ∀ n > 0, ∀ hb : 0 < b,
        Pressure.Geometry.Price n b (width_nonneg M) hb k (M.toll (width M)) δ := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2*(M.toll (width M)+2))
  filter_upwards [eventually_gt_atTop l] with k hk
  have hp : 0 < k := (Nat.zero_le _).trans_lt hk
  have h : 8*(M.toll (width M)+2) ≤ 4*(k:ℝ) := by
    linarith only [hl,Nat.cast_lt (α := ℝ) |>.mpr hk]
  exact ⟨hp,Pressure.Geometry.price (width_nonneg M) hp h⟩

theorem ready (hM : 24 ≤ 4*M.radius)
    (hc : 1 ≤ c) (hd : 1 ≤ D) (hp : 0 ≤ p) (hg : 0 ≤ γ) (hr : M.exponent + γ ≤ p)
    (hσ : 0 < σ) (hs : σ ≤ 1/8) {N : ℕ} (hN : 1 < N) :
    ∀ᶠ k : ℕ in atTop, ∃ δ ≥ (0:ℝ), ∀ᶠ m : ℕ in atTop,
      Ready M (N^(m+1)) k c D p δ γ σ := by
  have ht : 16 ≤ width M := by unfold width; linarith only [hM]
  have hm := (tendsto_pow_atTop_atTop_of_one_lt hN).comp (tendsto_add_atTop_nat 1)
  filter_upwards [storage M] with k hk
  obtain ⟨hk,δ,hδ,hg₀⟩ := hk
  have h₀ := Pressure.Grid.Orbit.charge ht rfl hk hc hd hp hg hr hg₀
  have hn : 0 ≤ Pressure.Grid.Orbit.coefficient M (width M) c D δ k :=
    (show (0:ℝ) ≤ 3 by norm_num).trans (Pressure.Grid.Orbit.lower ..)
  have h₁ := Pressure.select hn hσ (show σ < 2*(2:ℝ) - 3 by linarith only [hs])
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hm.eventually h₀,hm.eventually h₁] with m hb hu
  refine ⟨hu.1,hb,fun r C N D' eps h₁ h₂ h₃ h₄ => ?_⟩
  exact hu.2 r C N D' 1 0 eps h₁ h₂ h₃ zero_le_one le_rfl h₄

end Coupling.Static

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
