module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Result
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Use real operator norms in every estimate. Complex
differentiability is needed only along curves in a single disk.
Joint holomorphy of the primitives is sufficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Metric

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]

def Along (s : ℝ) (T : ℂ → V → W) : Prop :=
  ∀ {f : ℂ → V}, DifferentiableOn ℂ f (ball 0 s) →
    DifferentiableOn ℂ (fun t => T t (f t)) (ball 0 s)

def Within (s r : ℝ) (T : ℂ → V → W) : Prop :=
  ∀ {f : ℂ → V}, DifferentiableOn ℂ f (ball 0 s) →
    (∀ t ∈ ball 0 s, ‖f t‖ ≤ r) → DifferentiableOn ℂ (fun t => T t (f t)) (ball 0 s)

theorem Along.joint {s : ℝ} {T : ℂ → V → W}
    (h : DifferentiableOn ℂ (fun p : ℂ × V => T p.1 p.2) (ball 0 s ×ˢ Set.univ)) :
    Along s T := by
  intro f hf
  exact h.comp (differentiableOn_id.prodMk hf) fun _ ht => ⟨ht,Set.mem_univ _⟩

theorem Within.joint {s r : ℝ} {T : ℂ → V → W}
    (h : DifferentiableOn ℂ (fun p : ℂ × V => T p.1 p.2) (ball 0 s ×ˢ closedBall 0 r)) :
    Within s r T := by
  intro f hf hr
  exact h.comp (differentiableOn_id.prodMk hf) fun t ht =>
    ⟨ht,by simpa only [mem_closedBall,dist_zero_right] using hr t ht⟩

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    {curve : ℂ → Data E U} {start : ℂ → U → E} {advance : ℂ → ℕ → E → E}
    {C b D γ r s L : ℝ} {M : ℕ} {mask : ℕ → Bool}
    {X : ℂ → State E U}

structure Holomorphic (s r : ℝ) (curve : ℂ → Data E U)
    (start : ℂ → U → E) (advance : ℂ → ℕ → E → E) : Prop where
  read : ∀ j, Along s (fun t => (curve t).Q j)
  insert : ∀ j, Along s (fun t => (curve t).S j)
  linear : ∀ j, Along s (fun t => (curve t).A j)
  back : ∀ j, Along s (fun t => (curve t).R j)
  menu : Along s (fun t => (curve t).J)
  initial : Within s r start
  layer : ∀ j, Within s r (fun t => advance t j)

structure Smooth (s : ℝ) (X : ℂ → State E U) : Prop where
  tilt : DifferentiableOn ℂ (fun t => (X t).v) (ball 0 s)
  low : ∀ j, DifferentiableOn ℂ (fun t => (X t).low j) (ball 0 s)
  high : ∀ j, DifferentiableOn ℂ (fun t => (X t).high j) (ball 0 s)

namespace Holomorphic

variable (h : Holomorphic s r curve start advance)
include h

theorem lift (j : ℕ) : Along s (fun t => (curve t).lift j) := by
  cases j with
  | zero => exact h.menu
  | succ j => exact fun {_} hf => h.linear j (h.insert j (h.back j hf))

theorem field (hx : Smooth s X) (j : ℕ) :
    DifferentiableOn ℂ (fun t => (curve t).field (X t) j) (ball 0 s) :=
  (h.insert j (hx.low j)).add (hx.high j)

theorem sweep (hx : Smooth s X) (hv : ∀ t ∈ ball 0 s, ‖(X t).v‖ ≤ r)
    (hb : ∀ j, ∀ t ∈ ball 0 s, ‖(curve t).field (X t) j‖ ≤ r) (mask : ℕ → Bool) :
    Smooth s (fun t => (curve t).sweep (start t) (advance t) mask (X t)) := by
  have hf (j : ℕ) : DifferentiableOn ℂ
      (fun t => (curve t).feed (start t) (advance t) (X t) j) (ball 0 s) := by
    cases j with
    | zero => exact (h.initial hx.tilt hv).sub (h.menu hx.tilt)
    | succ j =>
      exact (h.linear j (hx.high j)).add
        ((h.layer j (h.field hx j) (hb j)).sub (h.linear j (h.field hx j)))
  have ha (j : ℕ) : DifferentiableOn ℂ
      (fun t => (curve t).adjust (start t) (advance t) (X t) j) (ball 0 s) :=
    (hx.low j).sub (h.read j (hf j))
  refine ⟨ha 0,fun j => ?_,fun j => ?_⟩
  · cases hm : mask j with
    | false =>
      simp only [Data.sweep,hm,Bool.false_eq_true,not_false_eq_true,ite_eq_right]
      exact differentiableOn_const _
    | true =>
      simp only [Data.sweep,hm,ite_eq_left]
      exact h.back j (ha (j+1))
  exact ((h.lift j (ha j)).add (hf j)).sub (h.insert j (hx.low j))

end Holomorphic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
