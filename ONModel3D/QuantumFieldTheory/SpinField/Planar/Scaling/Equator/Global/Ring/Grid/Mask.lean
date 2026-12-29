module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Mask.Definition
import Mathlib.Tactic.Linarith

/-! Window bounds and the two straight cross sections of a coloured nine-cell mask. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump

private theorem measurable_line (h : ℝ) (f : ℂ → ℝ) (hf : Continuous f)
    (b : ℤ → ℂ → Prop) (hb : ∀ i, MeasurableSet {z | b i z}) :
    MeasurableSet {z | line h (fun i => b i z) (f z)} := by
  unfold line
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.imp (MeasurableSet.const _) ?_
  refine MeasurableSet.imp (MeasurableSet.const _) ?_
  exact MeasurableSet.imp
    (isClosed_le (hf.sub continuous_const).abs continuous_const).measurableSet (hb i)

theorem window_cells (w h : ℝ) (b : ℤ → ℤ → Prop) : Sweep.Window (cells w h b) := by
  have hr := (Flat.window_room (3*w/2) (3*h/2))
  have hv : MeasurableSet {z : ℂ | line w (fun i => line h (b i) z.im) z.re} :=
    measurable_line w Complex.re Complex.continuous_re
      (fun i z => line h (b i) z.im) fun i =>
        measurable_line h Complex.im Complex.continuous_im (fun j _ => b i j)
          (fun j => MeasurableSet.const _)
  refine ⟨?_,hr.bounded.subset fun _ hz => ⟨hz.1,hz.2.1⟩⟩
  have hm := (isOpen_lt Complex.continuous_re.abs (continuous_const (y := 3*w/2))).measurableSet
  have hn := (isOpen_lt Complex.continuous_im.abs (continuous_const (y := 3*h/2))).measurableSet
  exact hm.inter (hn.inter hv)

theorem window_center (w h : ℝ) : Sweep.Window (center w h) :=
  Flat.window_room (w/2) (h/2)

variable {w h : ℝ} {b : ℤ → ℤ → Prop} {i : ℤ} {z : ℂ}

theorem disjoint_center (w h : ℝ) (hb : ¬ b 0 0) :
    Disjoint (center w h) (cells w h b) := by
  refine disjoint_left.mpr fun z hz hc => hb ?_
  exact hc.2.2 0 (by decide) (by decide) (by simpa using hz.1.le)
    0 (by decide) (by decide) (by simpa using hz.2.le)

private theorem near {u : ℝ} (hw : 0 < w) (hi : i = 1 ∨ i = -1)
    (hx : |u-(i:ℝ)*w| < w/4) :
    |u| < 3*w/2 ∧ ∀ p : ℤ → Prop, line w p u ↔ p i := by
  refine ⟨?_,fun p => ⟨?_,?_⟩⟩
  · rcases hi with rfl|rfl <;> norm_num at hx <;>
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hx).1],by linarith [(abs_lt.mp hx).2]⟩
  · exact fun h => h i (by omega) (by omega) (by linarith)
  intro hp j _ _ hj
  have he : |((i:ℝ)-j)*w| < w := by
    rw [sub_mul,abs_lt]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
    obtain ⟨h₃,h₄⟩ := abs_le.mp hj
    constructor <;> linarith
  rw [abs_mul,abs_of_pos hw,mul_lt_iff_lt_one_left hw] at he
  have h : -1 < i-j ∧ i-j < 1 := by exact_mod_cast abs_lt.mp he
  rwa [show j = i by omega]

theorem mem_u (hw : 0 < w) (hi : i = 1 ∨ i = -1)
    (hx : |z.re-(i:ℝ)*w| < w/4) (hy : |z.im| < 3*h/2) :
    z ∈ cells w h b ↔ line h (b i) z.im := by
  obtain ⟨ha,he⟩ := near hw hi hx
  simp only [cells,mem_ofPred_eq,ha,hy,true_and,he]

theorem mem_v (hh : 0 < h) (hi : i = 1 ∨ i = -1)
    (hy : |z.im-(i:ℝ)*h| < h/4) (hx : |z.re| < 3*w/2) :
    z ∈ cells w h b ↔ line w (fun j => b j i) z.re := by
  obtain ⟨ha,he⟩ := near hh hi hy
  simp only [cells,mem_ofPred_eq,hx,ha,true_and,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid
end
