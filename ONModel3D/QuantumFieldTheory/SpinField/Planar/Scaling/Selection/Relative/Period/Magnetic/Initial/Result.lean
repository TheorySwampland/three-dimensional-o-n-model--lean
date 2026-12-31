module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial measure for a fixed magnetic test. The arity
series evaluates against every bounded Borel table, uniformly
in the sense that one analytic measure supplies all the readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Layout

open MeasureTheory Network Network.Flow Real Finset
open Network.Flow.Slot (Local price point Mass)
open Packing (Points cube)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q Δ σ : ℝ} {k : ℕ}
    (g : Layout F u q) (η : Wide) (f : Fin 2 → Point 2 → ℝ) (w : ℕ → ℝ)

def reading (d : ℝ) (L : Table.Map (Local F u)) (c : Fin k → Fin 2) (x : Points k) : ℝ :=
  if Good q x then
    (∏ i, f (c i) (x i) * (g.unitAt x i).val^(-d)) * N.eval _ (point η (g.diagram c x)) L
  else 0

def test (Δ d : ℝ) (L : Table.Map (Local F u)) (y : Sample) : ℝ :=
  g.density η f w Δ y * exp ((d-Δ)*g.height y) * L (g.graph y)

theorem test_draw (Δ d : ℝ) (L : Table.Map (Local F u)) (c : Fin k → Fin 2) (x : Points k) :
    g.test η f w Δ d L (draw c x) = w k / k.factorial * g.reading η f d L c x := by
  by_cases hx : Good q x
  · have he : exp (d*g.depth x) = ∏ i, (g.unitAt x i).val^(-d) := by
      rw [depth,mul_sum,Real.exp_sum]
      refine prod_congr rfl fun i _ => ?_
      rw [Real.rpow_def_of_pos (g.unitAt x i).property]
      congr 1
      ring
    erw [test,density,ite_eq_left hx,g.height_eq c hx,reading,ite_eq_left hx,
      prod_mul_distrib,point,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul]
    change (w k / k.factorial * ∏ i, f (c i) (x i)) *
        (price F η.val (g.diagram c x).val * exp (Δ*g.depth x)) *
        exp ((d-Δ)*g.depth x) * L (g.diagram c x) = _
    rw [mul_assoc _ (_ * exp _) (exp _),mul_assoc _ (exp _) (exp _),← exp_add,
      ← add_mul,add_sub_cancel,he]
    ring
  erw [test,density,ite_eq_right hx,reading,ite_eq_right hx,zero_mul,zero_mul,mul_zero]

theorem integrable_test (hf : ∀ i, Continuous (f i)) (hw : ∀ k, |w k| ≤ 1)
    (hs : Placement.loss F η.val ≤ σ) (ha : 0 ≤ Δ+2*σ) (hu : 2*(Δ+2*σ)<3)
    {d : ℝ} (hd : |d-Δ| ≤ σ) (L : Table.Map (Local F u)) :
    Measurable (g.test η f w Δ d L) ∧ Integrable (g.test η f w Δ d L) sample := by
  have hm : Measurable (g.test η f w Δ d L) :=
    ((g.measurable_density η f w hf).mul ((g.measurable_height.const_mul (d-Δ)).exp)).mul
      ((Table.measurable L).comp g.measurable_graph)
  have hi := g.integrable_density η f w hf hw hs ha hu
  refine ⟨hm,(hi.mul_const ‖L‖).mono' hm.aestronglyMeasurable (.of_forall fun y => ?_)⟩
  rw [test,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (exp_pos _).le]
  refine mul_le_mul ?_ (Table.norm_eval_le L _) (norm_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd) (le_max_right _ _))) (abs_nonneg _)

theorem initial (hσ : 0 < σ) (hΔ : 0 < Δ) (hu : 2*(Δ+2*σ)<3)
    (hs : Placement.loss F η.val ≤ σ) (f : Fin 2 → Point 2 → ℝ)
    (hf : ∀ i, Continuous (f i)) (w : ℕ → ℝ) (hw : ∀ k, |w k| ≤ 1) :
    ∃ Y : ℝ → Mass F u, AnalyticAt ℝ Y Δ ∧ ∀ d : ℝ, |d-Δ| ≤ σ →
      ∀ L : Table.Map (Local F u),
        HasSum (fun k : ℕ => w k / k.factorial *
          ∑ c : Fin k → Fin 2, ∫ x, g.reading η f d L c x ∂Measure.pi (fun _ => cube))
          (N.eval _ (Y d) L) := by
  have ha : 0 ≤ Δ+2*σ := by positivity
  have hi := g.integrable_density η f w hf hw hs ha hu
  obtain ⟨Y,hY,he⟩ := analytic_measure (g.measurable_density η f w hf)
    g.measurable_height (fun _ => le_max_right ..) hσ hi Δ g.graph g.measurable_graph
  refine ⟨Y,hY,?_⟩
  intro d hd L
  rw [he d hd L]
  have ht := g.integrable_test η f w hf hw hs ha hu hd L
  refine (sample_sum ht.1 ht.2).congr_fun fun k => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => (g.test_draw η f w Δ d L c x).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Layout
end
