module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Phase

/-! The two bounded inverse operators recover the signed period powers simultaneously. No coefficient estimate is obtained by summing separate congruences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Lag.Ordinary (Encodes)
open scoped Topology


variable {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ} {θ : ℝ}


local notation "Op" => G →L[ℝ] G
local notation "Col" => Flow.Column X G
local notation "Line" => Flow.Seq (Flow.Column X G)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {M : G →L[ℝ] G}

theorem forward_apply (hm : IsUnit (upper X θ M)) (r : Col) (n : ℕ) :
    forward X θ M r n = θ^n • (M^n).comp r := by
  let p := forward X θ M r
  have he (i : ℕ) : p i - push θ (act X M p) i = Fold.inject r i :=
    congrArg (fun z : Line => z i) (DFunLike.congr_fun (upper_forward hm) r)
  induction n with
  | zero =>
    have h := he 0
    rw [push_zero,sub_zero] at h
    rw [pow_zero,pow_zero,one_smul]
    exact h
  | succ n ih =>
    have h := he (n+1)
    change p (n+1) - push θ (act X M p) (n+1) = 0 at h
    rw [push_succ,act_apply,sub_eq_zero] at h
    change p (n+1) = _
    change p n = _ at ih
    rw [h,ih,ContinuousLinearMap.comp_smul,smul_smul,pow_succ',pow_succ' M]
    rfl

private theorem cancel_column (hm : IsUnit M) {a b : Col} (ha : M.comp a = b) :
    a = (_root_.Ring.inverse M).comp b := by
  rw [← ha,← ContinuousLinearMap.comp_assoc]
  change a = (_root_.Ring.inverse M * M).comp a
  rw [_root_.Ring.inverse_mul_cancel _ hm]
  rfl

theorem backward_apply (h : IsUnit M) (hm : IsUnit (lower X θ M)) (r : Col) (n : ℕ) :
    backward X θ M r n = θ^n • ((_root_.Ring.inverse M)^n).comp r := by
  let p := backward X θ M r
  have he (i : ℕ) : M.comp (p i) - push θ p i = M.comp (Fold.inject r i) :=
    congrArg (fun z : Line => z i) (DFunLike.congr_fun (lower_backward hm) r)
  induction n with
  | zero =>
    have h₀ := he 0
    rw [push_zero,sub_zero] at h₀
    rw [pow_zero,pow_zero,one_smul]
    exact (cancel_column h h₀).trans (cancel_column h (rfl : M.comp r = M.comp r)).symm
  | succ n ih =>
    have h₀ := he (n+1)
    change M.comp (p (n+1)) - push θ p (n+1) = M.comp 0 at h₀
    rw [push_succ,ContinuousLinearMap.comp_zero,sub_eq_zero] at h₀
    change p (n+1) = _
    change p n = _ at ih
    rw [cancel_column h h₀,ih,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_smul,
      smul_smul,pow_succ',pow_succ' (_root_.Ring.inverse M)]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
