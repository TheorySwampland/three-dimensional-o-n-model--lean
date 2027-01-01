module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Arithmetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Matrix

/-! Stationary realization of the ordinary words yields the same relation for every pairing entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Filter Mark
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Germ (formal formal_mul formal_sum)
open scoped Topology Ring Classical

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {F : Frame κ}

structure Physical (Z : ι → MvPowerSeries ι ℝ) (L : Mark.Space (MvPowerSeries ι ℝ) →ₗ[MvPowerSeries ι ℝ] (MvPowerSeries ι ℝ))
    (U : (ι → ℝ) → Mark.Space ℝ →ₗ[ℝ] ℝ) : Prop where
  realizes : ∀ w, Realizes Z (moment L w) (fun z => moment (U z) w)
  analytic : ∀ᶠ z in 𝓝 0, ∀ w, AnalyticAt ℝ (fun y => moment (U y) w) z

variable {L : Mark.Space (MvPowerSeries ι ℝ) →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ}
    {U : (ι → ℝ) → Mark.Space ℝ →ₗ[ℝ] ℝ} (h : Physical Z L U)

set_option maxHeartbeats 1250000

include h in
theorem Physical.entry (F : Frame κ) (i j : κ) :
    Realizes Z (Book.entry (gram F L) i j) (fun z => Book.entry (gram F (U z)) i j) := by
  simp only [Book.entry,gram_entry,row_apply,column_apply,view_word]
  let W (k l : Fin F.ends.count) := join (F.topWord k Frame.unit.2) (F.lowWord l)
  exact Realizes.sum fun k : Fin F.ends.count =>
    (Realizes.constant Z (F.ends.right j k)).mul (Realizes.sum fun l : Fin F.ends.count =>
      (Realizes.constant Z (F.ends.left i l)).mul (h.realizes (W l k)))

def matrixAt (F : Frame κ) (U : (ι → ℝ) → Mark.Space ℝ →ₗ[ℝ] ℝ) (z : (ι → ℝ)) :
    (κ → ℝ) →L[ℝ] κ → ℝ :=
  LinearMap.toContinuousLinearMap (gram F (U z))

include h in
theorem Physical.analytic_gram (F : Frame κ) :
    AnalyticAt ℝ (matrixAt F U) 0 := by
  rw [show matrixAt F U = _ from funext fun z => (Cut.matrix_expansion (matrixAt F U z)).symm]
  exact Finset.analyticAt_fun_sum _ fun q _ => (h.entry F q.1 q.2).1.smul analyticAt_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
