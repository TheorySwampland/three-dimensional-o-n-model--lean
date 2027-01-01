module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A uniform signed estimate on finite magnetic cylinders applies to
an arbitrary bounded reading of the same magnetic record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Critical MeasureTheory
open Recovery.Strong.Magnetic (info)
open Recovery.Strong.Exterior (Cylinder)
open QFTInfra.Foundation (Point)
open scoped Classical
variable {O : Set (Point 2)} {X v : Field 2 → ℝ} {μ : FieldLaw 2} {C ε : ℝ}

def CylinderBound (μ : FieldLaw 2) (O : Set (Point 2)) (v : Field 2 → ℝ) (C : ℝ) :=
  ∀ Y, Cylinder O Y → (∀ ω, |Y ω| ≤ 1) → |∫ ω, Y ω * v ω ∂μ.toMeasure| ≤ C

theorem CylinderBound.transfer (h : CylinderBound μ O v C) (hv : MemLp v 2 μ.toMeasure)
    (hm : Measurable[info O] X) (hb : ∀ ω, |X ω| ≤ 1) :
    |∫ ω, X ω * v ω ∂μ.toMeasure| ≤ C := by
  have hx : MemLp X 2 μ.toMeasure := MemLp.of_bound
    (hm.mono (Recovery.Strong.Magnetic.info_le O) le_rfl).aestronglyMeasurable 1
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hb ω))
  refine le_of_forall_pos_le_add fun ε he => ?_
  let M := Real.sqrt (∫ ω, (v ω)^2 ∂μ.toMeasure)
  have hm₀ : 0 ≤ M := Real.sqrt_nonneg _
  have hm₁ : 0 < M + 1 := by positivity
  obtain ⟨Y,hY,hy,hxy⟩ := dense_clip hm hx hb (show 0 < (ε/(M+1))^2 by positivity)
  have hi := hY.memLp μ.toMeasure
  have he₁ := OrderedPhase.Wick.abs_integral_mul_le_sqrt
    (f := fun ω => X ω - Y ω) (g := v) (hx.sub hi).integrable_sq hv.integrable_sq
  have he₂ : |∫ ω, (X ω - Y ω) * v ω ∂μ.toMeasure| ≤ ε := by
    refine he₁.trans ?_
    have hs := Real.sqrt_le_sqrt hxy.le
    rw [Real.sqrt_sq (div_nonneg he.le hm₁.le)] at hs
    exact (mul_le_mul hs (le_add_of_nonneg_right zero_le_one) hm₀
      (div_nonneg he.le hm₁.le)).trans_eq (div_mul_cancel₀ ε hm₁.ne')
  simp only [sub_mul] at he₂
  rw [integral_sub (show Integrable (fun ω => X ω * v ω) μ.toMeasure from hx.integrable_mul hv)
    (show Integrable (fun ω => Y ω * v ω) μ.toMeasure from hi.integrable_mul hv)] at he₂
  rw [add_comm]
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he₂)).trans
    (add_le_add le_rfl (h Y hY hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
