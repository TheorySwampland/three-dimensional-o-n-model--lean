module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
import Mathlib.Tactic.Linarith

/-! Clip the approximating cylinder before estimating its error. This
keeps one uniform bound regardless of the number of magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Critical MeasureTheory
open Recovery.Strong.Magnetic (info)
open Recovery.Strong.Exterior (Cylinder)
open QFTInfra.Foundation (Point)
open scoped Classical
variable {O : Set (Point 2)} {X v : Field 2 → ℝ} {μ : FieldLaw 2} {C ε : ℝ}

def clipUnit (x : ℝ) := max (-1) (min 1 x)

theorem clipUnit_bound (x : ℝ) : |clipUnit x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self zero_le_one) (min_le_left _ _)⟩

theorem clipUnit_error {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    (x - clipUnit y)^2 ≤ (x - y)^2 := by
  apply sq_le_sq.mpr
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  unfold clipUnit
  rcases le_total y (-1) with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h),abs_of_nonneg (sub_nonneg.mpr h₁),
      abs_of_nonneg (sub_nonneg.mpr (h.trans h₁))]
    exact sub_le_sub_left h _
  rw [max_eq_right (le_min (neg_le_self zero_le_one) h)]
  rcases le_total y 1 with h' | h'
  · rw [min_eq_right h']
  rw [min_eq_left h',abs_of_nonpos (sub_nonpos.mpr h₂),
    abs_of_nonpos (sub_nonpos.mpr (h₂.trans h'))]
  exact neg_le_neg (sub_le_sub_left h' _)

theorem clip_cylinder (h : Cylinder O X) : Cylinder O (clipUnit ∘ X) := by
  obtain ⟨s,P,rfl⟩ := h
  exact ⟨s,BoundedContinuousFunction.ofNormedAddCommGroup (fun x => clipUnit (P x))
    (continuous_const.max (continuous_const.min P.continuous)) 1
    (fun x => (Real.norm_eq_abs _).trans_le (clipUnit_bound _)),rfl⟩

theorem dense_clip (hm : Measurable[info O] X) (hX : MemLp X 2 μ.toMeasure)
    (hb : ∀ ω, |X ω| ≤ 1) (he : 0 < ε) :
    ∃ Y, Cylinder O Y ∧ (∀ ω, |Y ω| ≤ 1) ∧
      (∫ ω, (X ω - Y ω)^2 ∂μ.toMeasure) < ε := by
  obtain ⟨Y,hY,hy⟩ := Recovery.Strong.Exterior.dense μ hm hX he
  have hc := clip_cylinder hY
  exact ⟨_,hc,fun _ => clipUnit_bound _,lt_of_le_of_lt
    (integral_mono (hX.sub (hc.memLp _)).integrable_sq (hX.sub (hY.memLp _)).integrable_sq
      (fun ω => clipUnit_error (hb ω) _)) hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
