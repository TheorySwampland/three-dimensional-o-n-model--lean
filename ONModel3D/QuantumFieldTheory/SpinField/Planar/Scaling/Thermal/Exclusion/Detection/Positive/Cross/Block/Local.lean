module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Shift
import Mathlib.Tactic.Abel

/-! Locality of a selected component. It suffices that the original
operator commute with every charge component of each exterior test.
We split the input vector, not the exterior operator series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Grading

open Filter Function
open scoped InnerProductSpace Topology

variable {Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] (g : Grading Γ E) (a : Γ) {T Y : E →L[ℝ] E}

theorem input_sub (T : E →L[ℝ] E) (i : Γ) (x : E) :
    g.select a T (g.part i x) = g.part (i-a) (T (g.part i x)) := by
  simpa only [sub_add_cancel] using g.input a T (i-a) x

theorem commute_degree {b : Γ} (hy : g.Degree b Y)
    (hc : ∀ x, T (Y x) = Y (T x)) (x : E) :
    g.select a T (Y x) = Y (g.select a T x) := by
  refine g.eq fun i => ?_
  rw [g.output,hy,hc,hy,hy,g.output,add_right_comm i a b]

theorem commute_part (hc : ∀ c x, T (g.select c Y x) = g.select c Y (T x))
    (i j : Γ) (x : E) :
    g.part i (g.select a T (Y (g.part j x))) =
    g.part i (Y (g.select a T (g.part j x))) := by
  let c := j - (i+a)
  have h₁ : j-c = i+a := by rw [show c = j - (i+a) from rfl,sub_sub_cancel]
  have h₂ : i+c = j-a := by unfold c; abel
  have he := congrArg (g.part i) (hc c (g.part j x))
  rw [g.output,g.input_sub,h₁,h₂] at he
  rwa [g.output,g.input_sub]

theorem commute (hc : ∀ c x, T (g.select c Y x) = g.select c Y (T x)) (x : E) :
    g.select a T (Y x) = Y (g.select a T x) := by
  refine g.eq fun i => ?_
  have hs := g.sum x
  have h₁ := (g.part i).hasSum ((g.select a T).hasSum (Y.hasSum hs))
  have h₂ := (g.part i).hasSum (Y.hasSum ((g.select a T).hasSum hs))
  exact h₁.unique (h₂.congr_fun fun j => g.commute_part a hc i j x)

theorem localize {U : Set (E →L[ℝ] E)}
    (hs : ∀ Y ∈ U, ∀ c, g.select c Y ∈ U)
    (ht : ∀ Y ∈ U, ∀ x, T (Y x) = Y (T x)) (Y : E →L[ℝ] E) (hy : Y ∈ U) (x : E) :
    g.select a T (Y x) = Y (g.select a T x) :=
  g.commute a (fun c => ht _ (hs Y hy c)) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Grading
end
