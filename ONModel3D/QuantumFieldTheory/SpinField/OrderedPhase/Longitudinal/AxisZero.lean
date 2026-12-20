module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveRank
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisCoefficient
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FirstTilts
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.TraceWave

/-! The rank bound at the angle with squared cosine 1/N forces the longitudinal wave to vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open PolynomialField

variable {N : ℕ+} {β : ℝ} {x y z : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

theorem HasWave.longitudinal_zero (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) :
    W (axisValue x) = 0 := by
  have hnum : 1 < (N.val : ℝ) := by exact_mod_cast (show 1 < N.val by omega)
  have ha₂ := (axisMoment_bounds hν hN hβ hm hxy).1
  have hy := hw.axis_ne_zero hν (by omega) hβ hm hxy
  have hxy' := hw.axis_product_eq hν hN hβ hm hxy (hw.first_transverse hν hN hβ hm hxy)
  refine axis_zero hnum hm.ne' ha₂.ne' hy (hw.axis_orthogonal hν hN hβ hxy)
    (hw.square_trace hν (by omega) hβ hxy) hxy' ?_
  intro c d
  have h : 1 < Real.sqrt (N.val : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hnum
  have hc : c ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_trans (by norm_num : (-1 : ℝ) < 0) (one_div_pos.mpr (zero_lt_one.trans h)),
      (div_lt_one (zero_lt_one.trans h)).mpr h⟩
  have hi := hw.signal_rank hν hN hβ hm hxy c hc (Pi.single 1 1) (Pi.single 2 1)
  dsimp only at hi
  rw [signalMap_single, signalMap_single] at hi
  change ¬ LinearIndependent ℝ ![W (observedAxis x y c d ^ (1:ℕ)),
    W (observedAxis x y c d ^ (2:ℕ))] at hi
  rw [pow_one, observed_sq, show observedAxis x y c d =
    c • axisValue x + d • axisValue y from rfl] at hi
  simpa only [map_add, map_smul] using hi

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
