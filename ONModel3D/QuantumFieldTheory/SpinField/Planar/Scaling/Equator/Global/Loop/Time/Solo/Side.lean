module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix.Base
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The raw isolated shoulder at aperture β uses the column estimate
at twice that parameter. The near and far errors are measured against
the same physical angular profile. No uniform bound in time is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion
open NonGaussian (betaChi)
open Plane (entropy)
open Window.Pulse

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α : ℝ}

private theorem fees {K L β E F H : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hb : 0 < β) (hE : 0 ≤ E) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    16*β^(1/8:ℝ)*(K * (1 + E)) + β*(L/(2*β)*(2*F)) + (1/2:ℝ)*H ≤
      (16*K+L+1)*(β^(1/8:ℝ)*(1+E)+F+H) := by
  rw [show β*(L/(2*β)*(2*F)) = L*F by field_simp,
    mul_add (16*K+L+1), mul_add (16*K+L+1)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [show 16*β^(1/8:ℝ)*(K*(1+E)) = 16*K*(β^(1/8:ℝ)*(1+E)) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith only [hK]) hF
  exact mul_le_mul_of_nonneg_right (by linarith only [hK,hL]) hH

theorem bound (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ β ∈ Ioc 0 δ, ∀ t : ℝ,
      Weighted α (error (entropy ν) β) t ∧
      smooth α (error (entropy ν) β) t ≤
        C * (β^(1/8:ℝ) * (1 + smooth α (Tube.arm (entropy ν) 1) t) +
          smooth α (signal (entropy ν) (far β)) t +
          smooth α (signal (entropy ν) (near β)) t) := by
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have hf := Plane.reflection hν
  have he := Probe.Straight.Side.exterior hν
  obtain ⟨K,hK,h⟩ := column (Plane.box hν) hs hf he hc hw
  have hl := localCost_nonneg α hK
  have hd : 0 ≤ farCost α := by unfold farCost; positivity
  refine ⟨1/2000000,16*localCost α K+farCost α+1,by norm_num,by positivity,?_⟩
  intro β hb t
  have hβ : 2*β ∈ Ioc (0:ℝ) (1/1000000) :=
    ⟨mul_pos two_pos hb.1,by linarith only [hb.2]⟩
  obtain ⟨hf',hn,hF,hN⟩ := profiles hs hf ha hβ (Prefix.straight hν ha t)
  have hE := smooth_nonneg ha (arm_nonneg hs) t
  have h₁ := mul_nonneg hl (add_nonneg zero_le_one hE)
  have hx := integrated hs hf he ha hβ h₁ hn (fun b hb' =>
    shell hs ha ha' hβ hb' (Prefix.arm hν ha t) hf' hK (h _ hβ b hb'))
  refine ⟨hx.1,hx.2.trans ?_⟩
  rw [far_smooth _ hβ,near_smooth _ hβ]
  exact fees hl hd hb.1 hE hF hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side
