module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Side.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An aperture-independent allowance for the thermal shoulder, uniform in the temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Side

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo Equator.Loop.Time.Solo.Side
open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion
open Equator.Window.Pulse

variable {α : ℝ}

theorem bound (hI : Input) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ τ : Length.Band, ∀ β ∈ Ioc 0 δ, ∀ t : ℝ,
      Weighted α (error (Surface.entropy τ) β) t ∧
      smooth α (error (Surface.entropy τ) β) t ≤
        C * (β^(1/8:ℝ) * (1 + smooth α (Tube.arm (Surface.entropy τ) 1) t) +
          smooth α (signal (Surface.entropy τ) (Equator.Loop.Time.Solo.far β)) t +
          smooth α (signal (Surface.entropy τ) (Equator.Loop.Time.Solo.near β)) t) := by
  obtain ⟨_,_,a⟩ := hI.panels
  obtain ⟨K,hK,h⟩ := thermal_column a
  have hl := localCost_nonneg α hK
  have hd : 0 ≤ farCost α := by unfold farCost; positivity
  refine ⟨1/2000000,16*localCost α K+farCost α+1,by norm_num,by positivity,?_⟩
  intro τ β hb t
  have hs := Surface.strip τ
  have hf := Surface.entropy_reflection τ
  have he := Surface.Rim.exterior τ
  have hβ : 2*β ∈ Ioc (0:ℝ) (1/1000000) :=
    ⟨mul_pos two_pos hb.1,by linarith only [hb.2]⟩
  obtain ⟨hf',hn,hF,hN⟩ := profiles hs hf ha hβ (Drift.Prefix.straight hI τ ha t)
  have hE := smooth_nonneg ha (arm_nonneg hs) t
  have h₁ := mul_nonneg hl (add_nonneg zero_le_one hE)
  have hx := integrated hs hf he ha hβ h₁ hn (fun b hb' =>
    shell hs ha ha' hβ hb' (Drift.Prefix.arm hI τ ha t) hf' hK (h τ _ hβ b hb'))
  refine ⟨hx.1,hx.2.trans ?_⟩
  rw [far_smooth _ hβ,near_smooth _ hβ]
  exact fees hl hd hb.1 hE hF hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Side
end
