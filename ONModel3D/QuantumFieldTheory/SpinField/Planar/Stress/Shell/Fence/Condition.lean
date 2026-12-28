module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Ratio

/-!
# Passing an insertion through a pinned interface

Beyond the separating section the graph may be changed. The only
equality required of the two couplings is on the edges touching
the open inner region.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Fence

open Joint

variable {I : Type} [Fintype I] [DecidableEq I] {S T O : Finset I}
    {V W F G H : Table I} {d : ℝ}

theorem exchange (hv : Positive V) (hw : Continuous W) (hd : Disjoint O T)
    (hf : Continuous F) (hh : Continuous H) (hu : Reads H O) :
    (∫ a, H a * average W (fun b => F b * given O T V a b) ∂XY.product I) =
      average W (fun z => F z * conditional T V H z) := by
  let A (a b : I → Circle) := H a * (F b * given O T V a b * W b)
  have hk : Continuous (fun p : (I → Circle) × (I → Circle) => given O T V p.1 p.2) :=
    continuous_given_comp O T hv.cont hv.pos id
  have hc : Continuous (Function.uncurry A) :=
    (hh.comp continuous_fst).fun_mul
      (((hf.comp continuous_snd).fun_mul hk).fun_mul (hw.comp continuous_snd))
  have hs := integral_integral_swap (f := A) (μ := XY.product I) (ν := XY.product I)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  have h₁ (a : I → Circle) : (∫ b, A a b ∂XY.product I) =
      H a * (∫ b, F b * given O T V a b * W b ∂XY.product I) := by
    unfold A
    rw [integral_const_mul]
  have h₂ (b : I → Circle) : (∫ a, A a b ∂XY.product I) =
      F b * conditional T V H b * W b := by
    rw [← integral_given hd hv.cont hh hu, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun a => ?_)
    dsimp only [A]
    ring
  simp_rw [h₁, h₂] at hs
  simp only [average, ← mul_div_assoc, integral_div, hs]

theorem conditional_reads (T : Finset I) (V H : Table I) :
    Reads (conditional T V H) T :=
  fun _ _ h => conditional_congr _ _ _ h

variable {E : Type} [Fintype E] {x y : E → I} {J L : E → ℝ}

theorem replace (ha : Agree x y J L O T) (hf : Continuous F) (hs : Away F O)
    (hh : Continuous H) (hu : Reads H O) :
    average (graphWeight x y J) (fun z => F z * H z) =
      average (graphWeight x y J) (fun z => F z * conditional T (graphWeight x y L) H z) := by
  rw [ha.test (Finset.Subset.refl O) hf hs hh hu]
  exact exchange (positive_graph _ _ _) (continuous_graphWeight _ _ _) ha.separate hf hh hu

end Fence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
