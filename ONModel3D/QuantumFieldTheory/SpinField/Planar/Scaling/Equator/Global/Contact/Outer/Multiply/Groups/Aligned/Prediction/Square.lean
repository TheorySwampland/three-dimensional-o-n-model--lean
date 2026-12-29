module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual
import Mathlib.Tactic.Linarith

/-! Bounded finite-label readings and their products preserve mean square convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter MeasureTheory Recovery.Separation.Transfer
open Redraw (flag label_vanishes)
open Recovery.Relay.Label (clip clip_nonneg clip_le_one clip_eq measurable_clip)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {F H : ℕ → Ω → ℝ} {f h : Ω → ℝ}

theorem mem_unit {g : Ω → ℝ} (hm : Measurable g) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    MemLp g 2 ν :=
  MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_of_nonneg (hb x).1]
    exact (hb x).2)

private theorem square_unit (hV : Vanishes ν (fun n x => F n x - f x))
    (hm : Measurable f) (hM : ∀ n, Measurable (F n))
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hB : ∀ n x, 0 ≤ F n x ∧ F n x ≤ 1) :
    Square ν F f := by
  have hf : MemLp f 2 ν := mem_unit hm hb
  have hF (n : ℕ) : MemLp (F n) 2 ν := mem_unit (hM n) (hB n)
  refine ⟨hf,hF,squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hV.2⟩
  refine integral_mono (((hF n).sub hf).integrable_sq) (hV.1 n).abs fun x => ?_
  have ha : |F n x - f x| ≤ 1 := abs_le.mpr ⟨by linarith [(hB n x).1,(hb x).2],
    by linarith [(hB n x).2,(hb x).1]⟩
  nlinarith only [sq_abs (F n x - f x),mul_le_of_le_one_right (abs_nonneg (F n x - f x)) ha]

theorem square_eval {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {A : ℕ → Ω → I} {a : Ω → I}
    (hm : Measurable a) (hM : ∀ n, Measurable (A n))
    (hs : ∀ i, Square ν (fun n x => flag i (A n x)) (fun x => flag i (a x)))
    {c : I → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    Square ν (fun n => c ∘ A n) (c ∘ a) := by
  have hone : Square ν (fun (_ : ℕ) (x : Ω) => flag () ()) (fun _ => flag () ()) := by
    simpa only [flag,ite_true] using
      (show Square ν (fun _ _ => 1) (fun _ => 1) from
        ⟨memLp_const _,fun _ => memLp_const _,by simp⟩)
  have hV : Vanishes ν (fun n x => c (A n x) - c (a x)) :=
    label_vanishes (b := fun _ => ()) (Q := fun _ _ => ()) hs (fun () => hone) (fun p => c p.1)
  exact square_unit hV ((measurable_of_countable c).comp hm)
    (fun n => (measurable_of_countable c).comp (hM n)) (fun x => hc (a x)) (fun n x => hc (A n x))

theorem square_unit_mul (hF : Square ν F f) (hH : Square ν H h)
    (hfm : Measurable f) (hFm : ∀ n, Measurable (F n))
    (hhm : Measurable h) (hHm : ∀ n, Measurable (H n))
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (h₁ : ∀ n x, 0 ≤ F n x ∧ F n x ≤ 1)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (h₂ : ∀ n x, 0 ≤ H n x ∧ H n x ≤ 1) :
    Square ν (fun n x => F n x * H n x) (fun x => f x * h x) :=
  square_unit (hF.product hH) (hfm.mul hhm) (fun n => (hFm n).mul (hHm n))
    (fun x => ⟨mul_nonneg (hf x).1 (hh x).1,(mul_le_of_le_one_right (hf x).1 (hh x).2).trans (hf x).2⟩)
    (fun n x => ⟨mul_nonneg (h₁ n x).1 (h₂ n x).1,(mul_le_of_le_one_right (h₁ n x).1 (h₂ n x).2).trans (h₁ n x).2⟩)

theorem square_clip_limit (hF : Square ν F f) (hm : Measurable f)
    (hb : ∀ n x, 0 ≤ F n x ∧ F n x ≤ 1) : Square ν F (clip ∘ f) := by
  have hp : MemLp (clip ∘ f) 2 ν :=
    mem_unit (measurable_clip.comp hm) fun x => ⟨clip_nonneg (f x),clip_le_one (f x)⟩
  refine ⟨hp,hF.varying,squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hF.limit⟩
  refine integral_mono (((hF.varying n).sub hp).integrable_sq)
    (((hF.varying n).sub hF.fixed).integrable_sq) fun x => ?_
  have h₀ := (hb n x).1
  have h₁ := (hb n x).2
  change (F n x - clip (f x))^2 ≤ (F n x - f x)^2
  by_cases hl : f x < 0
  · rw [show clip (f x) = 0 by simp [clip,min_eq_right (by linarith : f x ≤ 1),hl.le]]
    exact sq_le_sq.mpr (by rw [sub_zero,abs_of_nonneg h₀,abs_of_nonneg (by linarith)]; linarith)
  by_cases hu : 1 < f x
  · rw [show clip (f x) = 1 by simp [clip,min_eq_left hu.le]]
    exact sq_le_sq.mpr (by rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith)
  rw [clip_eq (le_of_not_gt hl) (le_of_not_gt hu)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
