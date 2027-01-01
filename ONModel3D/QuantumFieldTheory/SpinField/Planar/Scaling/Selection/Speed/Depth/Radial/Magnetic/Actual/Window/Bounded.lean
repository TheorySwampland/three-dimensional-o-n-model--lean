module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Scale
import Mathlib.Tactic.Positivity

/-! Apply the common moment bound before substituting the
detector response, with no dependence on the chosen test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Asymptotics Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Taylor (slow_add slow_const slow_pow slow_of_poly)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N i : ℕ} {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {F : ℕ → Row (Test.tests A) X} {R S : ℕ → ℕ}
    {f : ∀ s, (↥(box (R s)) → A) → ℝ} {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {C : ℝ}

open Reverse (normAt normAt_nonneg normAt_mono)
open Word.Arm (Sampling)

variable [MeasurableSpace A] [BorelSpace A] {z : ℕ → Letters A} {M d : ℕ}
    {u : ∀ k, Sampling X (k+1)}

theorem normalized (ha : PositiveScale l a) (h : Quoted g z S F k M)
    {j : ℕ → ℕ} (hj : Tendsto j l g)
    (hR : Slow l a (fun s => (R s:ℝ)))
    (hS : ∀ᶠ s in l, R s ≤ S (j s))
    (hf : ∀ᶠ s in l, normAt (z (j s)) M (f s) ≤ 1) :
    Slow l a (fun s => functional F j R f s k) := by
  obtain ⟨d,C,hC,hh⟩ := h
  have hc := (slow_const ha C).mul (slow_pow ha (slow_add (slow_const ha 1) hR) d)
  intro δ hδ
  refine IsBigO.trans ?_ (hc δ hδ)
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [hj.eventually hh,hS,hf] with s hs hs' hf
  exact (hs _ hs' _).trans (mul_le_of_le_one_right (by positivity) hf)

theorem substituted (ha : PositiveScale l a)
    (h : ∀ j ≤ k, Quoted g z S F j M)
    {j : ℕ → ℕ} (hj : Tendsto j l g)
    (hR : Slow l a (fun s => (R s:ℝ)))
    (hS : ∀ᶠ s in l, R s ≤ S (j s))
    (hf : ∀ᶠ s in l, normAt (z (j s)) M (f s) ≤ 1)
    {p : ℕ → FormalMultilinearSeries ℝ X X} (hp : Controlled l a p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in l, ‖(functional F j R f s).comp (p s) k‖ ≤ Real.exp (δ*window a s) := by
  exact slow_exp ha (composition ha hp (fun i hi => normalized ha (h i hi) hj hR hS hf)).norm hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
