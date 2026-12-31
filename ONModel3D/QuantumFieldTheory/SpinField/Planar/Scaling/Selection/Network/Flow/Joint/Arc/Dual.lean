module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Metric
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! The measured detector matrix is invertible at each cutoff.
The reverse matrix acts by the same inverse used in the analytic
definition of the normalized response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period Letter.Period.Magnetic.Germ
open Change (array array_read)
open Chart (back analytic_comp)
open Filter Module
open scoped Matrix Topology

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Basis ι ℝ E) (J : (ι → ℝ) ≃L[ℝ] E)
    (P : (ι → ℝ) → (ι → ℝ) →L[ℝ] E)

def forward (z : ι → ℝ) := e.equivFunL.toContinuousLinearMap.comp (P z)

def backward (z : ι → ℝ) :=
  (back J (P z)).comp e.equivFunL.symm.toContinuousLinearMap

theorem basis_single (i : ι) : e.equivFunL.symm (Pi.single i 1) = e i := by
  apply e.equivFunL.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext j
  change _ = e.equivFun (e i) j
  rw [Pi.single_apply,e.equivFun_self]
  by_cases h : i = j
  · subst i
    simp
  · simp [h,Ne.symm h]

variable {J P} (hp : AnalyticAt ℝ P 0) (hj : P 0 = J.toContinuousLinearMap)
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

omit [DecidableEq ι] in
include hp in
theorem forward_analytic : AnalyticAt ℝ (forward e P) 0 :=
  analytic_comp analyticAt_const hp

omit [DecidableEq ι] in
include hp hj in
theorem backward_analytic : AnalyticAt ℝ (backward e J P) 0 :=
  analytic_comp ((Letter.Strip.back_analytic J).comp_of_eq hp hj) analyticAt_const

include hp hj in
theorem inverse_matrix :
    array Z M (backward e J P) * array Z M (forward e P) = 1 := by
  rw [← compose Z M (backward_analytic e hp hj) (forward_analytic e hp),← identity Z M]
  apply agree
  have hc := Chart.cancellation (P := ContinuousLinearMap.id ℝ E) (J := J) hp hj
  filter_upwards [hc] with z hz
  refine ContinuousLinearMap.ext fun v => ?_
  change back J (P z) (e.equivFunL.symm (e.equivFunL (P z v))) = v
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun hz v

theorem reverse_order {R : Type} [CommRing R] {A B : Matrix ι ι R}
    (h : A*B = 1) : B*A = 1 := mul_eq_one_comm.mp h

def detector (hp : AnalyticAt ℝ P 0) (hj : P 0 = J.toContinuousLinearMap) : Metric.Change ι (Separated.Quotient Z M) :=
  ⟨array Z M (forward e P),array Z M (backward e J P),
    reverse_order (R := Separated.Quotient Z M) (inverse_matrix e hp hj Z M),inverse_matrix e hp hj Z M⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
end
