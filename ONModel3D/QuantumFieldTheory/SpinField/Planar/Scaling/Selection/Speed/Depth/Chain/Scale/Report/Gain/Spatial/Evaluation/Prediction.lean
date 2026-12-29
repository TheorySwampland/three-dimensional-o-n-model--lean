module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Prediction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A prediction estimate is a localization bound in the actual output Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial

open Reference Meet.Reading MeasureTheory NonGaussian
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Gap.Report (Test)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem prediction (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A H : Type} [Fintype A] [Fintype H] [MeasurableSpace A] [MeasurableSpace H]
        [StandardBorelSpace A] [StandardBorelSpace H] [Nonempty A] [Nonempty H]
        {q : Letters H} {p : Letters A} {r k m n : ℕ} {K : Site → Word H r → Law A}
        {B : ℝ} {f : Word H k → ℝ}
        (hp : ∀ S x, 0 < entries p S x) (G : Hilbert p),
        k ≤ Tree.combine m r → m ≤ n → Tree.Output K q.toMeasure p.toMeasure →
        Tree.Predicts K q.toMeasure p.toMeasure f G → 0 ≤ B → Test f B →
        (m + 16 ≤ n → Tree.Visits ν q.toMeasure id K n δ) →
        ‖G - (Hilbert.sample p hp).localize (box n) G‖ ≤
          C * (1 + (n : ℝ)) * Real.exp (-(c * ((n : ℝ) - m))) * B := by
  obtain ⟨δ, C, c, hδ, hC, hc, h⟩ := Tree.prediction hν ht
  refine ⟨δ, C, c, hδ, hC, hc, ?_⟩
  intro A H _ _ _ _ _ _ _ _ q p r k m n K B f hp G hk hm ho hG hB hf hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [residual_square hp]
  exact h hk hm ho hG hf ((Lp.memLp G).integrable (by norm_num))
    (Lp.stronglyMeasurable G).measurable hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial
end
