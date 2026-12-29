module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Metric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Experiment.Basis

/-! The ordinary Gram entry in the low-packet coordinates is the
actual real inner product on the fixed degree-three eigenspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Metric

open Critical MvPowerSeries
open Packet.Field (Model)
open Packet.Field.Low (Setup)
open scoped Matrix RealInnerProductSpace

variable {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m I}
    {F : Fin r → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {hz : ∀ i, constantCoeff (F i) = 0}

def setupGram (s : Setup v r) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => innerSL ℝ (s.orthonormalBasis.toBasis j) (s.orthonormalBasis.toBasis i)

theorem setupGram_eq_one (s : Setup v r) : setupGram s = 1 := by
  ext i j
  rw [Matrix.one_apply,setupGram,innerSL_apply_apply]
  change ⟪s.orthonormalBasis j,s.orthonormalBasis i⟫ = if i = j then 1 else 0
  simpa only [eq_comm] using orthonormal_iff_ite.mp s.orthonormalBasis.orthonormal j i

theorem setupGram_positive (s : Setup v r) : (setupGram s).PosDef := by
  rw [setupGram_eq_one]
  exact Matrix.PosDef.one

theorem from_setup (s : Setup v r)
    (A : Change (Fin r) (Separated.Quotient F M))
    {H : Matrix (Fin r) (Fin r) (Separated.Quotient F M)}
    (hA : A.val.map (zeroMap (F := F) (M := M) hz) = 1)
    (hH : H.map (zeroMap (F := F) (M := M) hz) = setupGram s) :
    ordinary (F := F) (M := M) hz A H = setupGram s ∧ (setupGram s).PosDef :=
  ⟨(ordinary_normalized (F := F) (M := M) A H hA).trans hH,setupGram_positive s⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Metric
end
