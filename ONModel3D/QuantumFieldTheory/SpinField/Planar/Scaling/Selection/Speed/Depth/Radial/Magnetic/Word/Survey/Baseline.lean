module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Basic

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Panel

/-! The zeroth coefficient of the actual response is the same
visited letter distribution on every input cylinder, including
the negative initial layers of a growing survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Filter Asymptotics Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent Meet.Green
open scoped Topology Classical
open Selection.Layer.Word (Approach Transform)
open Meet.Mixing (mean)
open Profile (test base)

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base ℕ V (E →L[ℝ] ℝ)} {l : Filter ℕ} {n : ℕ → ℕ}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {D : Detector A X} {L : Transform V (E →L[ℝ] ℝ)} {H : FormalMultilinearSeries ℝ V V}
    {q : Letters A} {Q : Reading.Sample B q} {u₀ : E →L[ℝ] ℝ}
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}
    {Λ : Reading.Exhaustion} {a : ℕ → ℝ} {y : ℕ → X}

theorem at_word (h : Approach l n t Z₀ H L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (s : ℕ) (i : ℤ) (S : Finset Site) (x : ↥S → A) :
    Selection.Path.origin (B.cylinders.words t r i S x s) = entries (z s i) S x := by
  change B.cylinders.entry S x (t.law s i + (r s 0 (fun _ => 0) i).2) = _
  rw [hs.zero]
  change B.cylinders.entry S x (t.law s i + 0) = _
  rw [add_zero]
  exact congrFun (congrFun (h.table s i) S) x

theorem baseline_test (h : Approach l n t Z₀ H L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (s : ℕ) (i : ℤ) (S : Finset Site) :
    base ∘ Profile.test (S := S) (B.cylinders.words t r) s i = mean (z s i) S := by
  funext f
  rw [Function.comp_apply,base,Profile.test_zero,mean]
  exact sum_congr rfl fun x _ => by rw [at_word h hs,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
