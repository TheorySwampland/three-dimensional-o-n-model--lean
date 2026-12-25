module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Upper
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Weight

/-! Domination for the defect of two far legs, arrival/square.md (4) and the end of that
page. Single outer points have a nonnegative defect, so the defect of a nonnegative window
is increasing, and two inner windows are paired by the positive form in the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open MeasureTheory
open Duration (Window windowed two)
open Ratio (defect defectForm defectForm_apply defect_comm defect_add defect_smul)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem defect_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (p : Window) {f g : Window}
    (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ defect i j ν p f g :=
  Graph.State.deficit_nonneg h hij p hf hg

/-- The defect of a nonnegative window is increasing. -/
theorem defect_mono (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (p : Window) {f g : Window}
    (hf : 0 ≤ f) (hfg : f ≤ g) : defect i j ν p f f ≤ defect i j ν p g g := by
  have hk : 0 ≤ g - f := sub_nonneg.mpr hfg
  have h1 := defect_nonneg h hij p hf hk
  have h2 := defect_nonneg h hij p hk hk
  have he : defect i j ν p g g =
      defect i j ν p f f + 2 * defect i j ν p f (g - f) + defect i j ν p (g - f) (g - f) := by
    have h3 : g = f + (g - f) := by abel
    conv_lhs => rw [h3, defect_add, defect_comm i j ν p f, defect_comm i j ν p (g - f),
      defect_add, defect_add, defect_comm i j ν p (g - f) f]
    ring
  rw [he]
  linarith

theorem defect_scale (p f : Window) (c : ℝ) :
    defect i j ν p (c • f) (c • f) = c ^ 2 * defect i j ν p f f := by
  rw [defect_smul, defect_comm, defect_smul]
  ring

/-- A window below a multiple of another one. -/
theorem defect_le_scale (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (p : Window) {f g : Window}
    {c : ℝ} (hf : 0 ≤ f) (hfg : f ≤ c • g) :
    defect i j ν p f f ≤ c ^ 2 * defect i j ν p g g :=
  (defect_mono h hij p hf hfg).trans_eq (defect_scale p g c)

/-- The defect is at most the square of the response. -/
theorem defect_le_sq (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {p f : Window} (hp : 0 ≤ p)
    (hf : 0 ≤ f) : defect i j ν p f f ≤ two i j ν p f ^ 2 := by
  have h1 : 0 ≤ windowed i j ν {p, p} {f, f} := by
    exact Duration.windowed_nonneg h hij (by simpa using hp) (by simpa using hf)
  rw [defect, sq]
  linarith

/-- The positive part of a window has a small defect if the window has one and its
negative part has a small response. -/
theorem defect_positive_part (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {p f g : Window}
    (hp : 0 ≤ p) (hg : 0 ≤ g) :
    defect i j ν p f f ≤ 2 * defect i j ν p (f - g) (f - g) + 2 * two i j ν p g ^ 2 := by
  have h1 := positive h hij p (f - g - g) hp
  have h2 := defect_le_sq h hij hp hg
  have e1 : defectForm i j ν p f f + defectForm i j ν p (f - g - g) (f - g - g) =
      2 * defectForm i j ν p (f - g) (f - g) + 2 * defectForm i j ν p g g := by
    have hs : defectForm i j ν p g f = defectForm i j ν p f g := defect_comm i j ν p g f
    simp only [map_sub, LinearMap.sub_apply, hs]
    ring
  simp only [defectForm_apply] at e1
  linarith

theorem defect_swap (p f : Window) : defect i j ν p f f = defect i j ν f p p := by
  rw [defect, defect, Leg.two_flip p f, Duration.Power.windowed_flip]

/-- Two inner windows against two legs of one outer window. -/
theorem windowed_pair (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (f g : Window) {w : Window}
    (hw : 0 ≤ w) : |windowed i j ν {f, g} {w, w} / 2 - two i j ν f w * two i j ν g w| ≤
      √(defect i j ν f w w * defect i j ν g w w) := by
  have h1 := Graph.State.deficit_sq_le h hij hw f g
  have h2 : windowed i j ν {f, g} {w, w} / 2 - two i j ν f w * two i j ν g w =
      -defect i j ν w f g := by
    rw [defect, Leg.two_flip f w, Leg.two_flip g w, Duration.Power.windowed_flip]
    ring
  rw [h2, abs_neg]
  refine Real.abs_le_sqrt ?_
  rw [defect_swap f w, defect_swap g w]
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
