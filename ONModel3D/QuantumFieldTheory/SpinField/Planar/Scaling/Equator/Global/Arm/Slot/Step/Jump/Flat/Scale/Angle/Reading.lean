module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Front
import Mathlib.Tactic.Linarith

/-! The lower slope is indexed by a second angle. Joint measurability
holds with either a fixed index or the current angle. A single radial
majorant works for all finite heights and slope choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Angle

open MeasureTheory Filter Real Set
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner

open Incidence (J)

variable {S : Finset Sweep.Site → ℝ} {M b N T A B s t l : ℝ}

def density (S : Finset Sweep.Site → ℝ) (b N T A B s t l : ℝ) :=
  l * (inside S (J T T (tan (s-b)) A (Path.bend b N t)) (Path.ray t l) -
       inside S (J T T (tan (s-b)) B (Path.bend b N t)) (Path.ray t l))

def row (S : Finset Sweep.Site → ℝ) (b N T A B s t : ℝ) :=
  ∫ l in Ioo 0 N, density S b N T A B s t l

private theorem measurable_price (S : Finset Sweep.Site → ℝ) (b N T A : ℝ)
    {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (fun w : ℝ × ℝ => inside S (J T T (tan (u w.1-b)) A (Path.bend b N w.1))
      (Path.ray w.1 w.2)) := by
  have hs : Measurable (fun w : (ℝ × ℝ) × ℂ => tan (u w.1.1-b)) := by
    simp only [tan_eq_sin_div_cos]
    fun_prop
  have hf : Measurable (fun w : (ℝ × ℝ) × ℂ => Path.bend b N w.1.1 w.2.im) := by
    simp only [Path.bend,cot_eq_cos_div_sin]
    fun_prop
  have hx : Measurable (fun w : (ℝ × ℝ) × ℂ => w.2.re) := Complex.measurable_re.comp measurable_snd
  have hy : Measurable (fun w : (ℝ × ℝ) × ℂ => w.2.im) := Complex.measurable_im.comp measurable_snd
  refine measurable_inside S
    (K := fun w : ℝ × ℝ => J T T (tan (u w.1-b)) A (Path.bend b N w.1)) ?_ ?_
  · exact ((measurableSet_lt measurable_const hy).inter
      ((measurableSet_lt hy measurable_const).inter
        (measurableSet_lt (measurable_const.sub (hs.mul hy)) hx))).union
      ((measurableSet_lt measurable_const hy).inter
        ((measurableSet_lt hy measurable_const).inter (measurableSet_lt hf hx)))
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    ((measurable_snd.mul (continuous_cos.measurable.comp measurable_fst)).prodMk
      (measurable_snd.mul (continuous_sin.measurable.comp measurable_fst)))

theorem measurable_density (S : Finset Sweep.Site → ℝ) (b N T A B : ℝ)
    {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (fun w : ℝ × ℝ => density S b N T A B (u w.1) w.1 w.2) :=
  measurable_snd.mul ((measurable_price S b N T A hu).sub (measurable_price S b N T B hu))

theorem measurable_row (S : Finset Sweep.Site → ℝ) (b N T A B : ℝ)
    {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (fun t => row S b N T A B (u t) t) :=
  (measurable_density S b N T A B hu).stronglyMeasurable.integral_prod_right.measurable

theorem density_slice (S : Finset Sweep.Site → ℝ) (b N T A B s t : ℝ) :
    Measurable (density S b N T A B s t) :=
  (measurable_density S b N T A B (measurable_const (a := s))).comp
    (measurable_const.prodMk measurable_id')

theorem density_bound (hs : SiteBound S M) (b T A B s t : ℝ) (hl : l ∈ Ioo 0 N) :
    ‖density S b N T A B s t l‖ ≤ N * (M+M) := by
  rw [density,Real.norm_eq_abs,abs_mul,abs_of_pos hl.1]
  exact mul_le_mul hl.2.le ((abs_sub _ _).trans
    (add_le_add (inside_bound hs _ _) (inside_bound hs _ _))) (abs_nonneg _) (hl.1.trans hl.2).le

theorem row_bound (hs : SiteBound S M) (b N T A B s t : ℝ) :
    |row S b N T A B s t| ≤ ∫ _ in Ioo (0:ℝ) N, N * (M+M) := by
  rw [row,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrableOn_const measure_Ioo_lt_top.ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
  exact density_bound hs b T A B s t hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Angle
end
