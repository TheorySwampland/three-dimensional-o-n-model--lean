module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Budget
import ONModel3D.StatisticalMechanics.Cylinder

/-! The finite detector takes the same accuracy as a scalar test, after paying one extra power for its fixed vector weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Filter Finset Asymptotics Reference
open Meet (PositiveScale window depth)
open Meet.Reading (positive)
open Actual.Reverse (lift)
open Actual.Window (evaluate)
open Actual.Overlap (readout)
open Actual.Update (average)
open Actual.Residual (unitScale)
open Chain.Scale.Report (layers)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w : ℕ → ℝ} {κ : ℝ} {D : Detector A X}
    {Z : ℕ → Letters A} {hκ : 0 < κ} {hz : ∀ s, Lower (Z s) κ}
    {G : ℕ → Actual.Row (Actual.Test.tests A) X}
    {s t k n N r B : ℕ} {x : X}

open Actual.Test (tests Dual)
open Meet.Reading (project Tests)

omit [MeasurableSpace A] [BorelSpace A] in
theorem operator_bound {d e : Dual A} {c : ℝ} (E : Detector A X)
    (hN : E.sites ⊆ box N)
    (h : ∀ f : Actual.Reverse.Test A N, (∀ z, |f z| ≤ 1) →
      |evaluate N f d - evaluate N f e| ≤ c) :
    ‖(tests A).cylinders.operator E d - (tests A).cylinders.operator E e‖ ≤
      (∑ z, ‖E.test z‖) * c := by
  let p (z : ↥E.sites → A) (u : ↥E.sites → A) : ℝ := if u = z then 1 else 0
  have hp (z : ↥E.sites → A) :
      (tests A).expand (box N) (p z ∘ project hN) = (tests A).word E.sites z := by
    rw [← Tests.expand_refine _ hN]
    simp [Tests.expand,p,ite_smul]
  rw [← map_sub,Meet.Detection.Cylinders.operator_apply,Detector.eval,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  rw [norm_smul,mul_comm ‖E.test z‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  change ‖(d-e) ((tests A).word E.sites z)‖ ≤ c
  rw [← hp,_root_.sub_apply,Real.norm_eq_abs]
  refine h _ fun u => ?_
  simp only [Function.comp_apply,p]
  split <;> simp

theorem Local.operator (h : Local l w hκ hz D G)
    (hw : PositiveScale l w) (E : Detector A X) (B N : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s in l, ∀ i : ℤ,
      (i.natAbs:ℝ) ≤ B*window w s → ∀ x, ‖x‖ ≤ radius w s →
      let t := move i s
      let u := move i (s+1)
      ‖(tests A).cylinders.operator E (localRow hκ hz G t k (gapAt D Z t u+x)) -
        (tests A).cylinders.operator E (localRow hκ hz G u k x)‖ ≤ w s^N := by
  obtain ⟨M,hM⟩ := (StatisticalMechanics.eventually_subset_box E.sites).exists
  filter_upwards [h (B+1) 1 (N+1)] with k hk
  filter_upwards [hk,hw.large,hw.window_top.eventually_ge_atTop M,
    Actual.Residual.absorb_nat hw (Nat.lt_succ_self N) (∑ z, ‖E.test z‖)]
    with s hs hu hm he i hi x hx
  have hp := zero_le_one.trans hu
  have hb : 1 ≤ ((B+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos B
  have hi' := hi.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hp)
  have hm' : M ≤ depth w (B+1) s ^ 1 := by
    rw [pow_one]
    exact Nat.cast_le.mp (hm.trans ((le_mul_of_one_le_left hp hb).trans (Meet.lower_depth ..)))
  exact (operator_bound E hM (hs i hi' x hx M hm')).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
