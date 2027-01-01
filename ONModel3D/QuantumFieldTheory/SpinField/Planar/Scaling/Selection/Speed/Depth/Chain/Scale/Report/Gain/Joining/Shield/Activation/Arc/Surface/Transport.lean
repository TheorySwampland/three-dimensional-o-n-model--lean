module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Response

/-! Push a complete local insertion back to the common sphere. Both the positional change of price and its physical conversion factor are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Real (exp)
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η a : Wide} {s t : ℝ}

variable {V : ℝ → Label I Z → Graph → ℝ} {k : Graph → ℝ}
    {R : ℝ → Table.Map (State I Z M n)}

variable {U : Type} [MeasurableSpace U] {P : ℝ → Table.Map U}
    {p d : U → ℝ} {C : ℝ}
    (φ : U → State I Z M n) (b : U → ℝ)
    (hφ : Measurable φ) (hb : Measurable b) (hC : 0 ≤ C) (h₁ : ∀ y, |b y| ≤ C)

theorem Reads.pull (h : Reads a R t k V)
    (hp : ∀ y, p y ≠ 0)
    (hc : ∀ y, p y * b y = d y * charge a (φ y))
    (hP : ∀ᶠ s in 𝓝 t, ∀ y, p y * P s y =
      d y * (k (φ y).2.val * V s (φ y).1 (φ y).2.val)) :
    P =ᶠ[𝓝 t] (N.pull φ b hφ hb hC h₁) ∘ R := by
  filter_upwards [h,hP] with s hs hs'
  refine Table.ext fun y => ?_
  apply mul_left_cancel₀ (hp y)
  change p y * P s y = p y * (b y * R s (φ y))
  rw [← mul_assoc,hc,mul_assoc,hs,hs']

theorem Reads.push (h : Reads a R t k V)
    (hp : ∀ y, p y ≠ 0)
    (hc : ∀ y, p y * b y = d y * charge a (φ y))
    (hP : ∀ᶠ s in 𝓝 t, ∀ y, p y * P s y =
      d y * (k (φ y).2.val * V s (φ y).1 (φ y).2.val))
    (z : N U) :
    ∀ᶠ s in 𝓝 t, N.eval U z (P s) =
      N.eval _ (N.push φ b hφ hb hC h₁ z) (R s) :=
  (h.pull φ b hφ hb hC h₁ hp hc hP).mono fun _ he => congrArg (N.eval U z) he

theorem Reads.component (h : Reads a R t k V)
    (hp : ∀ y, p y ≠ 0)
    (hc : ∀ y, p y * b y = d y * charge a (φ y))
    (hP : ∀ᶠ s in 𝓝 t, ∀ y, p y * P s y =
      d y * (k (φ y).2.val * V s (φ y).1 (φ y).2.val))
    {z : ℕ → N U} {w : State I Z M n} {L : ℝ → ℝ}
    (hz : Answers z P (charge a w) (k w.2.val) t L) :
    Answers (fun j => N.push φ b hφ hb hC h₁ (z j)) R (charge a w) (k w.2.val) t L := by
  have ht : Tendsto (fun y : ℝ => t+y) (𝓝 0) (𝓝 t) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using! ((continuous_const (y := t)).add continuous_id).tendsto 0
  filter_upwards [hz,ht.eventually (h.pull φ b hφ hb hC h₁ hp hc hP)] with y hy he
  refine hy.congr_fun fun j => ?_
  rw [he,Function.comp_apply,N.eval_push]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
