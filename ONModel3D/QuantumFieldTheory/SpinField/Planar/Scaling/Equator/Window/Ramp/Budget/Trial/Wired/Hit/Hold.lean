module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit.Vacuum

/-! On a word outside the target, the residual radii in the two
graphs evolve together at every holding step. Integrate the
vacuum comparison over exactly those same steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit

open MeasureTheory NonGaussian.Bridge Chain
open Thermal.Ring.Patch (oneRoot)
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (H : Finset V) {q : Option V → ℝ} {x : V} {w : List V}

omit [Fintype V] in
private theorem update (hx : x ∉ H) (q : Option V → ℝ) (t : ℝ) :
    Function.update q (some x) t ∘ oneRoot H =
      Function.update (q ∘ oneRoot H) x t := by
  funext i
  by_cases he : i = x
  · subst i
    simp [oneRoot, hx]
  by_cases hi : i ∈ H <;> simp [oneRoot, he, hi]

theorem hold_ratio (hq : q ≤ 1) (hw : ∀ i ∈ w, i ∉ H) :
    Z g 1 * integrate (w.map some) (Z (wire g H)) q ≤
      Z (wire g H) 1 * integrate w (Z g) (q ∘ oneRoot H) := by
  rw [← integrate_smul _ (measurable_Z (wire g H)), ← integrate_smul _ (measurable_Z g)]
  induction w generalizing q with
  | nil => exact vacuum_ratio g H hq
  | cons x w ih =>
    have hx := hw x List.mem_cons_self
    rw [List.map_cons, integrate, integrate, primitive, primitive,
      show (q ∘ oneRoot H) x = q (some x) by simp [oneRoot, hx]]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    have hu : Function.update q (some x) t ≤ 1 := by
      intro i
      by_cases he : i = some x
      · subst i
        rw [Function.update_self]
        exact ht.2.le.trans (hq _)
      rw [Function.update_of_ne he]
      exact hq _
    rw [← update H hx]
    exact ih hu fun i hi => hw i (List.mem_cons_of_mem _ hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit
