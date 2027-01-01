module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Physical
import Mathlib.Tactic.Linarith

/-! Extend the integrable unit reading by zero outside its original cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Layout

open Filter MeasureTheory Finset Network Network.Flow
open Critical (Spacing)
open Slot (Local price point)
open Packing (Points cube)
open QFTInfra.Foundation (Point Config)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q d : ℝ} {k : ℕ}
    (g : Layout F u q) (η : Wide) (c : Fin k → Fin 2)

def majorant (d : ℝ) (x : Points k) :=
  |g.reading η (fun _ _ => 1) d (unity F u) c x|

theorem majorant_nonneg (x : Points k) : 0 ≤ g.majorant η c d x := abs_nonneg _

theorem majorant_eq {x : Points k} (hx : Good q x) :
    g.majorant η c d x =
      (∏ i, (g.unitAt x i).val^(-d)) * price F η.val (g.family c x) := by
  unfold majorant
  simp only [reading,ite_eq_left hx,one_mul,point,map_smul,_root_.smul_apply,N.eval_dirac,
    smul_eq_mul,unity,Table.ofBound_apply,mul_one,diagram_val _ _ hx]
  exact abs_of_nonneg (mul_nonneg (prod_nonneg fun i _ =>
    Real.rpow_nonneg (g.unitAt x i).property.le _) (Slot.price_pos _ _ _).le)

theorem majorant_integrable (h : Admissible F η d) :
    Integrable (g.majorant η c d) := by
  let B := Set.univ.pi (fun _ : Fin k => Metric.closedBall (0 : Point 2) (1/2))
  have hb : (volume : Measure (Points k)).restrict B = Measure.pi (fun _ => cube) :=
    Measure.restrict_pi_pi (fun _ : Fin k => (volume : Measure (Point 2)))
      (fun _ => Metric.closedBall 0 (1/2))
  have hm : MeasurableSet B := MeasurableSet.univ_pi (fun _ => Metric.isClosed_closedBall.measurableSet)
  have hi : IntegrableOn (g.majorant η c d) B := by
    rw [IntegrableOn,hb]
    exact (g.integrable_reading η h (fun _ => continuous_const) (unity F u) c).abs
  refine ((integrable_indicator_iff hm).mpr hi).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ B
  · exact Set.indicator_of_mem hx _
  have hq : q < 1/2 := (lt_of_le_of_lt
    (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans g.protect) g.pos.le)) g.room).trans g.small
  have hn : ¬ Good q x :=
    fun hx' => hx fun i _ => mem_closedBall_zero_iff.mpr ((hx' i).1.trans hq.le)
  rw [Set.indicator_of_notMem hx,majorant,reading,ite_eq_right hn,abs_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Layout
end
