module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use one fixed scale for the original disks and their reciprocal disks. The disk radii and the distance of the center from the origin are the only size parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)
open Refined.Blend (Growth)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {P Q R X L B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {p c : ℂ} {s t a b r i o d C ε : ℝ}

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

variable [TopologicalSpace.SeparableSpace H]

omit [TopologicalSpace.SeparableSpace H] in
theorem cost_nonneg (hC : 0 ≤ C) (d : ℝ) : 0 ≤ cost C d := by
  unfold cost Log.loss
  positivity

theorem scaled (hm : Seamless M₀) (hc : Corner.Circles G) (hs : 0 < s)
    (hC : 0 ≤ C) (h : Local W G.vacuum ε C)
    (hd : d ∈ Ioo (0:ℝ) ε) (hd' : d ≤ 1) (hz : ‖c‖ ≤ s)
    (hl : d^4*s ≤ b) (hb : b ≤ s) (hr : b + 100*d*s ≤ r) :
    Price (M₀ (ball c r)) G.vacuum (M₀ (ball c r)).commutant (M₀ (ball c b)) (cost C d) := by
  have hp := hd.1
  have h₁ : b ≤ r := by linarith only [hr,show 0 ≤ 100*d*s by positivity]
  have h₂ : 0 < b := lt_of_lt_of_le (by positivity) hl
  have h₃ : ‖s⁻¹ • c‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,inv_mul_le_iff₀ hs,mul_one]
    exact hz
  have h₄ : b/s + 100*d ≤ r/s := by
    rw [le_div_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
    exact hr
  refine disk hm hc (cost_nonneg hC _) (h₂.trans_le h₁) h₁ (fun n => ?_)
  have hh := h hd hd' h₃ ((le_div_iff₀ hs).mpr hl) ((div_le_one hs).mpr hb) h₄ (n/s)
  have hw (A : Set ℂ) : W A = M₀ (s • A) := rfl
  simp only [hw,outer,smul_set_inter₀ hs.ne',Transverse.outside_scaled hs,
    smul_ball hs.ne',Real.norm_of_nonneg hs.le,smul_inv_smul₀ hs.ne',smul_zero,
    mul_div_cancel₀ _ hs.ne',smul_set_empty] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
