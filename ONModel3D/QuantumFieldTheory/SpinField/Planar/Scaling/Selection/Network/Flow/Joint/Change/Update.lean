module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fold
import Mathlib.Tactic.NormNum

/-! The analytic update equivalently sums the weighted transfer
coefficients in operator norm before either input is supplied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Letter.Period Letter.Period.Magnetic.Germ
open Chart (analytic_comp)
open Module
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000
open Flow.Frame (functional level level_norm updateBound)

variable {ι τ : Type} [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] (r : ℕ)

local notation "G" => (Fin r → ℝ)
local notation "W" => (τ → ℝ)
local notation "Z" => Table.Map (ℕ × (τ × τ))

def updateOp (n : ℕ) : Z →L[ℝ] Update G W :=
  ((ContinuousLinearMap.compL ℝ (Seq (Column G W)) (Column G W) (Column G W)).flip
    (Seq.eval n)).comp ((ContinuousLinearMap.compL ℝ G W W).comp (matrix.comp (level n)))

section

variable {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]

theorem bilinear_sum {A : ℕ → X →L[ℝ] Y →L[ℝ] V} {B : X →L[ℝ] Y →L[ℝ] V}
    (h : ∀ x y, HasSum (fun n => A n x y) (B x y)) {c : ℕ → ℝ} (hc : Summable c)
    (hp : ∀ n, 0 ≤ c n) (hb : ∀ n x y, ‖A n x y‖ ≤ c n * (‖x‖ * ‖y‖)) : HasSum A B := by
  have hh : Summable A := by
    refine Summable.of_norm_bounded (f := A) hc fun n =>
      ContinuousLinearMap.opNorm_le_bound (A n) (hp n) fun x =>
        ContinuousLinearMap.opNorm_le_bound (A n x) (mul_nonneg (hp n) (norm_nonneg x)) fun y => ?_
    rw [mul_assoc]
    exact hb n x y
  obtain ⟨P,hP⟩ := hh
  have he : B = P := by
    refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    have hx := (ContinuousLinearMap.apply ℝ (Y →L[ℝ] V) x).hasSum hP
    exact (h x y).unique ((ContinuousLinearMap.apply ℝ V y).hasSum hx)
  exact he.symm ▸ hP

omit [CompleteSpace V] in
theorem sample_bilinear [Fintype ι] [DecidableEq ι]
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    {A : ℕ → X →L[ℝ] Y →L[ℝ] V} {B : X →L[ℝ] Y →L[ℝ] V} (hs : HasSum A B)
    {x : (ι → ℝ) → X} {y : (ι → ℝ) → Y}
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0)
    (L : V →L[ℝ] ℝ) (μ : Dual ℝ (Separated.Quotient D M)) :
    HasSum (fun n => μ (sample D M (fun z => L (A n (x z) (y z)))))
      (μ (sample D M (fun z => L (B (x z) (y z))))) := by
  have he := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Y)
    (F := (Y →L[ℝ] V) →L[ℝ] V) (ContinuousLinearMap.apply ℝ V) (y 0)
  have hl := analytic_comp (analyticAt_const (v := L)) (he.comp hy)
  exact sample_operator D M hs hx hl μ

end

theorem update_hasSum : HasSum (updateOp (τ := τ) r) (functional r) := by
  have hc : Summable (updateBound (κ := τ)) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _
  have hm (k : ℕ) : ‖(matrix (κ := τ) (ι := τ)).comp (level k)‖ ≤ updateBound (κ := τ) k := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [updateBound,mul_comm]
    exact mul_le_mul_of_nonneg_right (level_norm k) (norm_nonneg _)
  exact bilinear_sum (X := Z) (Y := Seq (Column G W)) (V := Column G W)
    (A := updateOp r) (B := functional r) (Frame.functional_sum r) hc
    (fun n => le_trans (norm_nonneg ((matrix (κ := τ) (ι := τ)).comp (level n))) (hm n)) (fun n x y => gather_bound hm x y n)

variable [Fintype ι] [DecidableEq ι] (D : ι → MvPowerSeries ι ℝ) (M : ℕ)

theorem sample_update {x : (ι → ℝ) → Z} {y : (ι → ℝ) → Seq (Column G W)}
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0)
    (i : τ) (j : Fin r) (μ : Dual ℝ (Separated.Quotient D M)) :
    HasSum (fun n => μ (sample D M (fun z =>
      entry i j ((matrix (level n (x z))).comp (y z n)))))
      (μ (sample D M (fun z => entry i j (functional r (x z) (y z))))) := by
  exact sample_bilinear D M (X := Z) (Y := Seq (Column G W)) (V := Column G W)
    (update_hasSum r) hx hy (entry i j) μ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
