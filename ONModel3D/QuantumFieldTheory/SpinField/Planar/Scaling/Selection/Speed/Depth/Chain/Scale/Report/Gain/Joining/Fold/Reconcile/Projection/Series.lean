module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Jet
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! Collect all diagonal coefficients at one physical direction. Equality
of germs suffices, and the normalization is the one used by the arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset PowerSeries Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}

def jet (f : X → ℝ) (x : X) : PowerSeries ℝ := PowerSeries.mk fun i => jetValue f i x

theorem coeff_jet (f : X → ℝ) (x : X) (i : ℕ) :
    coeff i (jet f x) = jetValue f i x := coeff_mk _ _

theorem jet_congr (h : f =ᶠ[𝓝 0] g) (x : X) : jet f x = jet g x := by
  ext i
  rw [coeff_jet,coeff_jet,jetValue,jetValue,(h.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]

theorem jet_const (r : ℝ) (x : X) : jet (fun _ => r) x = C r := by
  ext i
  rw [coeff_jet,jetValue,coeff_C]
  cases i with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ i => simp [iteratedFDeriv_succ_const]

theorem jet_sum {I : Type} [Fintype I] {F : I → X → ℝ}
    (h : ∀ i, AnalyticAt ℝ (F i) 0) (x : X) :
    jet (fun z => ∑ i, F i z) x = ∑ i, jet (F i) x := by
  ext n
  rw [coeff_jet,map_sum,jetValue,
    iteratedFDeriv_fun_sum_apply (f := F) (fun i _ => (h i).contDiffAt),
    _root_.sum_apply,Finset.smul_sum]
  exact sum_congr rfl fun i _ => (coeff_jet (F i) x n).symm

theorem jet_scale (a : ℝ) (hf : AnalyticAt ℝ f 0) (x : X) :
    jet (fun z => a * f z) x = a • jet f x := by
  ext n
  rw [coeff_jet,map_smul,coeff_jet,jetValue,jetValue]
  change _ • iteratedFDeriv ℝ n (fun z => a • f z) 0 (fun _ => x) = _
  rw [iteratedFDeriv_const_smul_apply' hf.contDiffAt,_root_.smul_apply,smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
