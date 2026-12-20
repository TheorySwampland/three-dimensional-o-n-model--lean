module

public import ONModel3D.StatisticalMechanics.Prism.Deficit
public import ONModel3D.StatisticalMechanics.Prism.Reversible
public import ONModel3D.StatisticalMechanics.Prism.Likelihood

/-! The central entropy comparison in ising-ii/prism/bridge.md, (1).
Here m = L-1. Extending the odd column on the left gives the pair
(0,1), and extending it on the right gives (-1,0). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Transfer

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

theorem bridge (m : ℕ) :
    1 - (∫ z, Real.sqrt (A.gain m (m+1) z.1) * Real.sqrt (A.gain m (m+1) z.2)
      ∂(A.edge m m).toMeasure) ≤ A.loss m m := by
  rw [loss,← cost_first,← cost_second]
  exact deficit_bound (A.edge_symm m) (A.edge_psd m) (A.gain_pos _ _)
    (A.gain_pos _ _) (A.integral_gain m m) (A.gain_step m m)

theorem variation (m : ℕ) :
    (∫ z, |A.gain m (m+1) z.1 - A.gain m (m+1) z.2| ∂(A.edge m m).toMeasure)^2 ≤
      8 * A.loss m m := by
  rw [loss,← cost_first,← cost_second]
  exact variation_deficit_bound (A.edge_symm m) (A.edge_psd m) (A.gain_pos _ _)
    (A.gain_pos _ _) (A.integral_gain m m) (A.gain_step m m)

theorem center_bound (m : ℕ) (F : C(X × X,ℝ)) (M : ℝ) (hM : ∀ z, |F z| ≤ M) :
    ((∫ z, F z ∂(A.edge m (m+1)).toMeasure) -
      (∫ z, F z ∂(A.edge (m+1) m).toMeasure))^2 ≤ 8 * M^2 * A.loss m m := by
  rw [← extend_right,← extend_left,loss,← cost_first,← cost_second,← neg_sub,
    neg_sq]
  exact test_deficit_bound (A.edge_symm m) (A.edge_psd m) (A.gain_pos _ _)
    (A.gain_pos _ _) (A.integral_gain m m) (A.gain_step m m) F M hM

end Transfer

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
