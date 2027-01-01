module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Moving

/-! Vary a bounded measurable price as an analytic parameter. The map from this price to the pushed normal functionals is continuous and linear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {W U : Type} [MeasurableSpace W] [MeasurableSpace U]
    {f : ℕ → N U} {T : ℝ → Table.Map W} {t p k A B : ℝ}
    {L : ℝ → ℝ} {P : ℝ → N U →L[ℝ] N W}

variable (φ : U → W) (hφ : Measurable φ)

def by_table (b : Table.Map U) : N U →L[ℝ] N W :=
  N.push φ (fun y => b y) hφ (Table.measurable b) (norm_nonneg b)
    (fun y => by rw [← Real.norm_eq_abs]; exact Table.norm_eval_le b y)

def by_test (b : Table.Map U) : Table.Map W →L[ℝ] Table.Map U :=
  N.pull φ (fun y => b y) hφ (Table.measurable b) (norm_nonneg b)
    (fun y => by rw [← Real.norm_eq_abs]; exact Table.norm_eval_le b y)

theorem by_table_value (b : Table.Map U) (x : N U) (g : Table.Map W) :
    N.eval W (by_table φ hφ b x) g = N.eval U x (by_test φ hφ b g) := rfl

theorem by_test_value (b : Table.Map U) (g : Table.Map W) (u : U) :
    by_test φ hφ b g u = b u * g (φ u) := rfl

theorem by_table_bound (b : Table.Map U) : ‖by_table φ hφ b‖ ≤ ‖b‖ :=
  N.norm_push_le _ _ _ _ _ _

def multiplier : Table.Map U →L[ℝ] N U →L[ℝ] N W :=
  LinearMap.mkContinuous {
    toFun := by_table φ hφ
    map_add' b d := by
      apply ContinuousLinearMap.ext
      intro x
      apply N.ext
      intro g
      rw [_root_.add_apply,map_add,_root_.add_apply,by_table_value,by_table_value,
        by_table_value,← map_add]
      refine congrArg (N.eval U x) (Table.ext fun u => ?_)
      exact add_mul (b u) (d u) (g (φ u))
    map_smul' c b := by
      apply ContinuousLinearMap.ext
      intro x
      apply N.ext
      intro g
      change N.eval W (by_table φ hφ (c • b) x) g = N.eval W (c • by_table φ hφ b x) g
      rw [map_smul,_root_.smul_apply,by_table_value,by_table_value,← map_smul]
      refine congrArg (N.eval U x) (Table.ext fun u => ?_)
      exact mul_assoc c (b u) (g (φ u))
    } 1 (fun b => by rw [one_mul]; exact by_table_bound φ hφ b)

theorem multiplier_apply (b : Table.Map U) : multiplier φ hφ b = by_table φ hφ b := rfl

theorem multiplier_coeff {b : ℝ → Table.Map U} (h : AnalyticAt ℝ b t) (j : ℕ) :
    coeff t (multiplier φ hφ ∘ b) j = by_table φ hφ (coeff t b j) := by
  have hp := ((multiplier φ hφ).analyticAt _).comp h
  exact congrFun ((expands hp).unique ((expands h).map (multiplier φ hφ))
    (.of_forall fun _ => rfl)) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
