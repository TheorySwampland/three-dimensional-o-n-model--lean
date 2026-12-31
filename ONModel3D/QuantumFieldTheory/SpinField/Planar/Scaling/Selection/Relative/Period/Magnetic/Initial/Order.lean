module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Result
import Mathlib.Tactic.Positivity

/-! Each arity separately defines a normal reading. Convergence
of the exterior table is needed only on the ordinary diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Filter Finset Network Network.Flow
open Slot (Local point)
open Packing (Points cube)
open QFTInfra.Foundation (Point)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {u q d Δ σ : ℝ} {k : ℕ}

def Admissible (F : Frame κ) (η : Wide) (d : ℝ) : Prop :=
  ∃ Δ σ : ℝ, Placement.loss F η.val ≤ σ ∧ 0 ≤ Δ+2*σ ∧ 2*(Δ+2*σ)<3 ∧ |d-Δ| ≤ σ

namespace Layout

variable (g : Layout F u q) (η : Wide) {f : Fin 2 → Point 2 → ℝ}

theorem integrable_reading (hw : Admissible F η d) (hf : ∀ i, Continuous (f i))
    (L : Table.Map (Local F u)) (c : Fin k → Fin 2) :
    Integrable (g.reading η f d L c) (Measure.pi fun _ => cube) := by
  obtain ⟨Δ,σ,hs,ha,hu,hd⟩ := hw
  obtain ⟨hm,hi⟩ := g.integrable_test η f (fun _ => 1) hf (by simp) hs ha hu hd L
  have hk := (integrable_sum_measure_iff.mp hi).1 k
  have hc := (integrable_sum_measure_iff.mp hk).1 c
  have ht := (integrable_map_measure hm.aestronglyMeasurable
    (measurable_draw c).aemeasurable).mp hc
  refine (ht.const_mul (k.factorial:ℝ)).congr (.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [test_draw,← mul_assoc,mul_one_div,div_self (by positivity),one_mul]

def unity (F : Frame κ) (u : ℝ) : Table.Map (Local F u) :=
  Table.ofBound (fun _ => 1) measurable_const 1 (by simp)

theorem reading_eq (f : Fin 2 → Point 2 → ℝ) (d : ℝ) (L : Table.Map (Local F u))
    (c : Fin k → Fin 2) (x : Points k) :
    g.reading η f d L c x =
      g.reading η f d (unity F u) c x * L (g.diagram c x) := by
  simp only [reading,point,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul,
    unity,Table.ofBound_apply,mul_one]
  split <;> simp [mul_assoc]

theorem reading_limit (hw : Admissible F η d) (hf : ∀ i, Continuous (f i))
    {L : Table.Map (Local F u)} {Y : ℕ → Table.Map (Local F u)}
    (c : Fin k → Fin 2) {C : ℝ}
    (hb : ∀ n x, Good q x → ‖Y n (g.diagram c x)‖ ≤ C)
    (ht : ∀ x, Good q x →
      Tendsto (fun n => Y n (g.diagram c x)) atTop (𝓝 (L (g.diagram c x)))) :
    Tendsto (fun n => ∫ x, g.reading η f d (Y n) c x ∂Measure.pi (fun _ => cube)) atTop
      (𝓝 (∫ x, g.reading η f d L c x ∂Measure.pi (fun _ => cube))) := by
  refine tendsto_integral_of_dominated_convergence
    (fun x => ‖g.reading η f d (unity F u) c x‖ * C)
    (fun n => (g.integrable_reading η hw hf (Y n) c).aestronglyMeasurable)
    ((g.integrable_reading η hw hf (unity F u) c).norm.mul_const C)
    (fun n => .of_forall fun x => ?_)
    (.of_forall fun x => ?_)
  · by_cases hx : Good q x
    · rw [reading_eq,norm_mul]
      exact mul_le_mul_of_nonneg_left (hb n x hx) (norm_nonneg _)
    simp [reading,hx]
  by_cases hx : Good q x
  · simp_rw [fun n => reading_eq g η f d (Y n) c x,reading_eq g η f d L c x]
    exact tendsto_const_nhds.mul (ht x hx)
  simp [reading,hx]

end Layout
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
