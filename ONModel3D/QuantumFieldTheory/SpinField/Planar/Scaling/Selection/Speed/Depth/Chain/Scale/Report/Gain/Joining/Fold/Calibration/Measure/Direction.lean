module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Window

/-! A single analytic scalar table gives the same complex radius and bound on every unit direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Filter Metric Network Network.Flow Acceleration
open Acceleration.Scalar (Hull embed)
open scoped Classical Topology

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

theorem directions {f : B → Tape} (hf : AnalyticAt ℝ f 0) :
    ∃ s D : ℝ, 0 < s ∧ ∀ v : B, ‖v‖ ≤ 1 →
      ∃ Z : Window (fun t : ℝ => f (t • v)), Z.radius = s ∧ Z.bound = D := by
  have hu : AnalyticAt ℝ (Function.uncurry (fun _ : ℝ => f)) 0 :=
    hf.comp_of_eq (ContinuousLinearMap.snd ℝ ℝ B |>.analyticAt 0) rfl
  obtain ⟨g,hg⟩ := Scalar.form hu
  let h : Hull B → Hull Tape := fun x => g 0 x
  let i := ContinuousLinearMap.inr ℂ ℂ (Hull B)
  have hh : AnalyticAt ℂ (Function.uncurry g) (i 0) := by rw [map_zero]; exact hg.analytic
  have ha : AnalyticAt ℂ h 0 := hh.comp
    (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := Hull B) (F := ℂ × Hull B) i 0)
  have hb := ha.continuousAt.tendsto.norm.eventually_le_const (lt_add_one ‖h 0‖)
  obtain ⟨s,hs,he⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hb)
  refine ⟨s,‖h 0‖+1,hs,fun v hv => ?_⟩
  have hz (z : ℂ) (hm : z ∈ ball (0:ℂ) s) : z • embed B v ∈ ball (0 : Hull B) s := by
    rw [mem_ball_zero_iff,norm_smul,Scalar.embed_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt (mem_ball_zero_iff.mp hm)
  refine ⟨⟨fun z => h (z • embed B v),s,‖h 0‖+1,hs,?_,?_,?_⟩,rfl,rfl⟩
  · intro z hm
    have hv' : AnalyticAt ℂ (fun w : ℂ => w • embed B v) z :=
      analyticAt_id.smul analyticAt_const
    exact show AnalyticAt ℂ (h ∘ (fun w : ℂ => w • embed B v)) z from
      (he (hz z hm)).1.comp_of_eq hv' rfl
  · exact fun z hm => (he (hz z hm)).2
  intro t
  have hw := hg.read 0 (t • v)
  rw [Complex.ofReal_zero,map_smul,RCLike.real_smul_eq_coe_smul (K := ℂ) t] at hw
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
