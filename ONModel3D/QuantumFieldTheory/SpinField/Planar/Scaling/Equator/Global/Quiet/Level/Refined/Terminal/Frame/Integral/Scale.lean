module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Integral.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The nested chips use a quartic width while the outer display uses a fixed positive radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral

open Real Set Filter MeasureTheory
open Tip (angleOf bend)
open Strong.Hinge (Paid Priced Average zone)
open Latitude (widths)
open scoped Topology NNReal ENNReal

variable {r u v l w L t X A B C h δ : ℝ} {e : Bool}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

open Pivot.Tent (chip)

def ratio (t : ℝ) := (10:ℝ)^25 / t^2

theorem ratio_pos (ht : 0 < t) : 0 < ratio t := by unfold ratio; positivity

theorem chip_price (h : Priced x M l δ C) (hc : 0 ≤ C)
    (hl : L ∈ Ioc (0:ℝ) (1/10^80)) (ht : L ≤ l) (hd : L^2 ≤ δ) :
    Average (Paid x M (chip L/2) (4*(chip L)^4)) (5*C*1*weight L) := by
  have hp := hl.1
  have h₁ : chip L/2 ∈ Ioc (0:ℝ) 1 := by
    unfold chip
    exact ⟨by positivity,by linarith only [hl.2]⟩
  have h₂ : 4*(chip L)^4 ≤ L^2*(chip L/2)^2 := by
    unfold chip
    linarith only [show 0 ≤ L^4 by positivity]
  refine average h hc ⟨hp,hl.2.trans (by norm_num)⟩ h₁ ?_ ?_
    (h₂.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))) (by rwa [one_mul])
  · unfold chip
    linarith only [hp,ht]
  unfold chip
  linarith only [mul_le_mul_of_nonneg_right hl.2 (show 0 ≤ L^4 by positivity),
    show 0 ≤ L^4 by positivity]

theorem full_price (h : Priced x M l δ C) (hc : 0 ≤ C)
    (hl : L ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (hr : t ≤ l) (hd : Pivot.Tent.width L ≤ δ*t^2) :
    Average (Paid x M t (Pivot.Tent.width L)) (5*C*ratio t*weight L) := by
  refine average h hc hl ht hr ?_ hd ?_
  · unfold Pivot.Tent.width
    exact (pow_le_pow_of_le_one hl.1.le hl.2 (by decide : 2 ≤ 5)).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  apply le_of_eq
  unfold ratio Pivot.Tent.width
  have := ht.1
  field_simp

theorem small (hl : 0 < l) (hd : 0 < δ) (ht : 0 < t) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), L ∈ Ioc (0:ℝ) (1/10^80) ∧ L ≤ l ∧ 10^16*L ≤ t ∧
      L^2 ≤ δ ∧ Pivot.Tent.width L ≤ δ*t^2 := by
  have hi : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs := hi.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hs
  have h₁ := hi.const_mul ((10:ℝ)^16)
  have h₂ := hs.const_mul ((10:ℝ)^25)
  rw [mul_zero] at h₁ h₂
  filter_upwards [self_mem_nhdsWithin,hi.eventually_le_const (by norm_num : (0:ℝ)<1/10^80),
    hi.eventually_le_const hl,h₁.eventually_le_const ht,hs.eventually_le_const hd,
    h₂.eventually_le_const (show 0 < δ*t^2 by positivity)] with L hL ha hb h₁ h₂ h₃
  exact ⟨⟨hL,ha⟩,hb,h₁,h₂,h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral
end
