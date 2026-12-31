module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Display

/-! A varying column or observation does not alter the geometric
decay of the marked transfer when tested against one stationary jet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Letter.Period Letter.Period.Magnetic.Germ
open Chart (analytic_comp)
open Module

variable {ι X Y : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : (ι → ℝ) → X} {g : (ι → ℝ) → Y →L[ℝ] ℝ}
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

theorem geometric {A : ℕ → X →L[ℝ] Y} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ n, ‖A n‖ ≤ K * (1/4:ℝ)^n)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (μ : Dual ℝ (Separated.Quotient Z M)) :
    ∃ C ≥ (0:ℝ), ∀ n, |μ (sample Z M (fun z => g z (A n (f z))))| ≤ C * (1/4:ℝ)^n := by
  let e : X →L[ℝ] (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y
  have he := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X)
    (F := (X →L[ℝ] Y) →L[ℝ] Y) e (f 0)
  have hL := analytic_comp hg (he.comp hf)
  obtain ⟨y,hy⟩ := sample_linear Z M hL μ
  refine ⟨‖y‖ * K,mul_nonneg (norm_nonneg _) hK,fun n => ?_⟩
  have h : μ (sample Z M (fun z => g z (A n (f z)))) = y (A n) :=
    hy (ContinuousLinearMap.apply ℝ ℝ (A n))
  rw [h,← Real.norm_eq_abs,mul_assoc]
  exact (y.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))

open Slot (Room Mass)
open Mark (observe)

variable {κ : Type} {F : Frame κ} {o : F.Tables} {u : Wide} {γ q : ℝ}
    (h : Room F q u γ) {x : (ι → ℝ) → Table.Map F.Tone} {v : (ι → ℝ) → Mass F q}

theorem geometric_arm (hx : AnalyticAt ℝ x 0) (hv : AnalyticAt ℝ v 0) (O : Family)
    (μ : Dual ℝ (Separated.Quotient Z M)) :
    ∃ C ≥ (0:ℝ), ∀ n, |μ (sample Z M (fun z => observe h o x O z (h.advance n (v z))))| ≤
      C * (1/4:ℝ)^n := by
  have hk := Slot.Room.budget_nonneg F 0
  rw [Slot.Room.budget,pow_zero,mul_one] at hk
  exact geometric Z M hk h.advance_norm hv
    ((Slot.pairing_analytic h.fit.one h.upper u O o _).comp hx) μ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
