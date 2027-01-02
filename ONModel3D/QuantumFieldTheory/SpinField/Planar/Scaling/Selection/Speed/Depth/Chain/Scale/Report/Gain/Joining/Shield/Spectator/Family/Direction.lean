module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Series
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-! Each direction uses the same analytic map on the ambient space. A single fixed power of the parameter clears the directional velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter
open scoped Classical Topology NNReal ENNReal

variable {V B E F G : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {δ : V → B} {f : V → ℝ → E} {g : V → ℝ → F}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem along_zero {x : B → E} {x₀ : E} (h : x 0 = x₀) (d : B) :
    (fun z : ℝ => x (z • d)) 0 = x₀ := by simpa only [zero_smul] using h

theorem along_analytic {x : B → E} (h : AnalyticAt ℝ x 0) (d : B) :
    AnalyticAt ℝ (fun z : ℝ => x (z • d)) 0 :=
  h.comp_of_eq ((ContinuousLinearMap.toSpanSingleton ℝ d).analyticAt _) (zero_smul ℝ d)

structure Across (δ : V → B) (f : V → ℝ → E) : Prop where
  analytic : ∀ i, AnalyticAt ℝ (f i) 0
  lift : ∃ m : ℕ, ∃ a : ℝ × B → E, AnalyticAt ℝ a 0 ∧
    ∀ i t, a (t,t • δ i) = t^m • f i t

namespace Across

theorem const (δ : V → B) (x : E) : Across δ (fun _ _ => x) :=
  ⟨fun _ => analyticAt_const,0,fun _ => x,analyticAt_const,by simp⟩

theorem line (δ : V → B) {x : B → E} (hx : AnalyticAt ℝ x 0) :
    Across δ (fun i t => x (t • δ i)) :=
  ⟨fun i => along_analytic hx (δ i),0,fun z => x z.2,hx.comp_of_eq analyticAt_snd rfl,by simp⟩

theorem velocity (δ : V → B) {a : B → B →L[ℝ] E} (ha : AnalyticAt ℝ a 0) :
    Across δ (fun i t => a (t • δ i) (δ i)) := by
  refine ⟨fun i => ((ContinuousLinearMap.apply ℝ E (δ i)).analyticAt _).comp
    (along_analytic ha (δ i)),1,fun z => a z.2 z.2,?_,fun i t => ?_⟩
  · exact ((ContinuousLinearMap.id ℝ (B →L[ℝ] E)).analyticAt_bilinear _).comp
      ((ha.comp_of_eq analyticAt_snd rfl).prod analyticAt_snd)
  dsimp only
  rw [pow_one,map_smul]

theorem linear (hf : Across δ f) (L : E →L[ℝ] F) :
    Across δ (fun i t => L (f i t)) := by
  obtain ⟨m,a,ha,he⟩ := hf.lift
  exact ⟨fun i => (L.analyticAt _).comp (hf.analytic i),m,L ∘ a,
    (L.analyticAt _).comp ha,fun i t => by rw [Function.comp_apply,he,map_smul]⟩

theorem bilinear (hf : Across δ f) (hg : Across δ g) (L : E →L[ℝ] F →L[ℝ] G) :
    Across δ (fun i t => L (f i t) (g i t)) := by
  obtain ⟨m,a,ha,he⟩ := hf.lift
  obtain ⟨n,b,hb,hd⟩ := hg.lift
  refine ⟨fun i => (L.analyticAt_bilinear _).comp ((hf.analytic i).prod (hg.analytic i)),
    m+n,fun z => L (a z) (b z),(L.analyticAt_bilinear _).comp (ha.prod hb),fun i t => ?_⟩
  dsimp only
  rw [he,hd,map_smul L,_root_.smul_apply,map_smul,pow_add,smul_smul]

end Across

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
