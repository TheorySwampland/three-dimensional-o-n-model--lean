module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Column

/-! The arm series converges in operator norm. Each scalar reading of
a stationary jet therefore commutes with the sum, even when both
the inserted column and the exterior are analytic variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Letter.Period Letter.Period.Magnetic.Germ
open Chart (analytic_comp)
open Module

variable {ι X Y : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : (ι → ℝ) → X} {g : (ι → ℝ) → Y →L[ℝ] ℝ}
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ)

theorem sample_operator {A : ℕ → X →L[ℝ] Y} {B : X →L[ℝ] Y} (hs : HasSum A B)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (μ : Dual ℝ (Separated.Quotient D M)) :
    HasSum (fun n => μ (sample D M (fun z => g z (A n (f z)))))
      (μ (sample D M (fun z => g z (B (f z))))) := by
  let e : X →L[ℝ] (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y
  have he := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X)
    (F := (X →L[ℝ] Y) →L[ℝ] Y) e (f 0)
  have hL := analytic_comp hg (he.comp hf)
  obtain ⟨y,hy⟩ := sample_linear D M hL μ
  have h (P : X →L[ℝ] Y) : μ (sample D M (fun z => g z (P (f z)))) = y P :=
    hy (ContinuousLinearMap.apply ℝ ℝ P)
  simp only [h]
  exact y.hasSum hs

open Slot (Room Mass)
open Slot.Room (budget budget_sum budget_nonneg)

variable {κ : Type} {F : Frame κ} {q γ : ℝ} {u : Wide} (h : Room F q u γ)
    (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]

local notation "W" => Mass F q

def armOp (n : ℕ) : Seq (Column G W) →L[ℝ] Column G W :=
  (ContinuousLinearMap.compL ℝ G W W (h.armTerm n 1)).comp (Seq.eval n)

set_option maxHeartbeats 1100000 in
theorem arm_hasSum : HasSum (armOp h G) h.armSum := by
  have hh : Summable (armOp h G) := by
    refine Summable.of_norm_bounded (f := armOp h G) (budget_sum F) fun n =>
      ContinuousLinearMap.opNorm_le_bound (armOp h G n) (mul_nonneg (pow_nonneg zero_le_two _)
        (budget_nonneg _ _)) fun x => ?_
    have hb := gather_bound h.armTerm_bound 1 x n
    rw [norm_one,one_mul] at hb
    exact hb
  obtain ⟨P,hP⟩ := hh
  have he : h.armSum = P := ContinuousLinearMap.ext fun x =>
    (gather_apply h.armTerm_bound (budget_sum F) 1 x).unique
      ((ContinuousLinearMap.apply ℝ (Column G W) x).hasSum hP)
  exact he.symm ▸ hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
