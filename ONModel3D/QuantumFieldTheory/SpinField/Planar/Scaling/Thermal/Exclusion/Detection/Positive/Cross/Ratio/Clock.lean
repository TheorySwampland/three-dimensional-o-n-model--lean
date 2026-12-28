module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Meet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Dense

/-! Strong continuity of dilations makes every scalar pairing
continuous in log time. The two fixed ratios therefore determine
the orbit under every positive time shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio

open Filter Function Real
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber)
open Mixing (RegularHeat)
open Delete.Exterior (Motion System)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {x : P.E}
  {d s t b : ℝ} {J : ℕ}

theorem continuous_scale (G : Motion P) (x : P.E) :
    Continuous (fun a : ℝ => G.L (exp a) x) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have he : Tendsto (fun r => exp (r-a)) (𝓝 a) (𝓝 1) := by
    simpa only [Pi.sub_apply,id_eq,sub_self,exp_zero] using
      ((continuous_id.sub (continuous_const (y := a))).rexp.tendsto a)
  have hu := (G.strong (G.L (exp a) x)).tendsto.comp he
  simp only [G.identity] at hu
  refine hu.congr fun r => ?_
  rw [comp_apply,G.product _ (exp_pos _) _ (exp_pos _),← exp_add,sub_add_cancel]

theorem continuous_orbit (G : Motion P) (x : P.E) (d : ℝ) :
    Continuous (fun a : ℝ => G.orbit d x (exp a)) :=
  (((continuous_const (y := (2:ℝ))).mul continuous_exp).rpow_const
    (fun a => Or.inl (mul_pos (by norm_num : (0:ℝ)<2) (exp_pos a)).ne')).smul
    (continuous_scale G x)

theorem continuous_test (G : Motion P) (x y : P.E) :
    Continuous (fun a : ℝ => ⟪step G (exp a) x,y⟫_ℝ) := by
  have ht (z : P.E) : Continuous (fun a : ℝ => G.L (exp (-a)) z) :=
    (continuous_scale G z).comp continuous_neg
  refine ((G.H.continuous.comp (ht x)).inner (𝕜 := ℝ) (ht y)).congr fun a => ?_
  simp only [step,comp_apply,ContinuousLinearMap.comp_apply,exp_neg]
  rw [← (G.L (exp a)).adjoint_inner_right,G.dual _ (exp_pos _)]

variable (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
include h hn hh

theorem extend (h₂ : Meet G d x 1 2) (h₃ : Meet G d x 1 3) (ht : 0 < t) :
    Meet G d x 1 t := by
  have hd : Dense (times h hn hh d x : Set ℝ) := by
    apply dense_log
    · change Meet G d x 1 (exp (log 2))
      rwa [exp_log (by norm_num)]
    · change Meet G d x 1 (exp (log 3))
      rwa [exp_log (by norm_num)]
  unfold Meet
  refine ext_inner_right ℝ fun y => ?_
  have hc := isClosed_eq (continuous_test G (G.orbit d x 1) y)
    (((step G 1).continuous.comp (continuous_orbit G x d)).inner (𝕜 := ℝ) (continuous_const (y := y)))
  have he := closure_minimal (s := (times h hn hh d x : Set ℝ)) (fun _ hu =>
    congrArg (fun z => ⟪z,y⟫_ℝ) hu) hc (hd (log t))
  simpa only [Set.mem_ofPred_eq,comp_apply,exp_log ht] using he

theorem advance (h₂ : Meet G d x 1 2) (h₃ : Meet G d x 1 3)
    (hs : 0 < s) (ht : 0 < t) :
    step G t (G.orbit d x s) = G.orbit d x (s+t) := by
  have hr : 0 < (s+t)/s := by positivity
  have he := (extend h hn hh h₂ h₃ hr).scale one_pos hr hs
  rw [mul_one,mul_div_cancel₀ _ hs.ne'] at he
  exact later h hn hh hs ht he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio
end
