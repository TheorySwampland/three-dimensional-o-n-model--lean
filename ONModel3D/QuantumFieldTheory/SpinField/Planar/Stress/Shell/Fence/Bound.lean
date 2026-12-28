module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Fence.Dual

/-!
# Bounding a separated response by tests on the interface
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

variable {E : Type} [Fintype E] {x y : E → I} {J L : E → ℝ}

theorem bound {C : ℝ} (ha : Agree x y J L O T) (hC : 0 ≤ C)
    (hf : Continuous F) (hs : Away F O) (hb : ∀ z, |F z| ≤ 1)
    (hh : Continuous H) (hu : Reads H O)
    (hm : ∀ a, marginal T (graphWeight x y J) a ≤ C * marginal T (graphWeight x y L) a)
    (ht : ∀ U : Table I, Continuous U → Reads U T → (∀ z, |U z| ≤ 1) →
      average (graphWeight x y L) (fun z => U z * H z) ≤ d) :
    |average (graphWeight x y J) (fun z => F z * H z)| ≤ C * d := by
  let V := graphWeight x y L
  let W := graphWeight x y J
  let q := conditional T V H
  have hv : Positive V := positive_graph _ _ _
  have hw : Positive W := positive_graph _ _ _
  have hq : Continuous q := continuous_conditional T hv.cont hv.pos hh
  have hr : Reads q T := conditional_reads _ _ _
  have hL : Agree x y L L O T :=
    ⟨ha.separate, fun _ _ => rfl, fun e h h' =>
      ha.neighbor e h (by rwa [ha.equal e h])⟩
  rw [replace ha hf hs hh hu]
  refine (hw.abs_le (hf.fun_mul hq) hq.abs (d := 1) (fun z => ?_)).trans ?_
  · rw [abs_mul, one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb z)
  rw [one_mul]
  have hQr : Reads (fun z => |q z|) T := fun z w h => congrArg abs (hr z w h)
  refine (Delete.avg_le hw.cont hv.cont hm hq.abs (fun _ => abs_nonneg _) hQr).trans
    (mul_le_mul_of_nonneg_left ?_ hC)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let U (z) := sign ε (q z)
  have hU : Continuous U := (sign_cont hε).comp hq
  have hrU : Reads U T := fun z w h => congrArg (sign ε) (hr z w h)
  have ha' := ht U hU hrU (fun z => sign_bound hε (q z))
  rw [replace hL hU (hrU.away hL.separate.symm) hh hu] at ha'
  exact (avg_sign hv hq hε).trans (add_le_add_left ha' ε)

end Fence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
