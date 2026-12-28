module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Control
import Mathlib.Tactic.Positivity

/-! The field estimates on a short reference path follow from the two
bounded coefficient identities and first derivative bounds on the
analytic operators. The constants are fixed across the entire path. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set Meet
open scoped Topology ENNReal

variable {ι E T F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ℝ → Type*} [∀ r, NormedAddCommGroup (U r)] [∀ r, NormedSpace ℝ (U r)]
    {W : T → E →L[ℝ] F} {D : T → E →L[ℝ] E} {k : ℕ}

variable [CompleteSpace E] [CompleteSpace F] {l : Filter ι}
    {Y : ι → FormalMultilinearSeries ℝ E T} {q : ι → FormalMultilinearSeries ℝ E F}
    {g : ι → FormalMultilinearSeries ℝ E E} {w L : ι → ℝ} {P : ι → Flow E U}
    {p : FormalMultilinearSeries ℝ T (E →L[ℝ] F)}
    {b : FormalMultilinearSeries ℝ T (E →L[ℝ] E)} {a : T} {R R' : ℝ≥0∞}

theorem fieldControl_of_coefficients {A : Operator E U} {B : ℝ}
    (hA : A.Bounds B) (ha : ∀ᶠ i in l, A.Along (P i))
    (hW : HasFPowerSeriesOnBall W p a R)
    (hD : HasFPowerSeriesOnBall D b a R') (hY : BoundedCoeff l Y)
    (hu : Tendsto (fun i => origin (Y i)) l (𝓝 a)) (hg : BoundedCoeff l g)
    (hm : Multiple l w (fun i => (q i).derivSeries - substitute p a (Y i)) g)
    (hm' : Multiple l w (fun i => (g i).derivSeries - substitute b a (Y i)) g)
    (hw : Tendsto w l (𝓝 0)) (hz : Tendsto (fun i => (P i).drift.actual 0) l (𝓝 0))
    (hL : Tendsto L l (𝓝 0)) (hc : ∀ᶠ i in l, Curve (P i).v (P i).velocity (L i))
    (he : ∀ᶠ i in l, Evaluation (P i) (k+1) (Y i) (q i) (g i) W D) :
    ∃ C > (0 : ℝ), ∀ᶠ i in l, Residue.FieldControl (P i) (k+1) C (w i) := by
  obtain ⟨M, hM, hbound⟩ := defect_of_coefficients hW hD hY hu hg hm hm' hw hz hL hc he
  refine ⟨max M B, hM.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [ha, hbound] with i hi hi'
  refine ⟨fun r hr t ht => (hi' r hr t ht).trans ?_,
    fun r hr s hs t ht => (hA.loss hi hr hs ht).trans ?_,
    fun t ht => (hA.last hi ht).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hs.2.le)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
