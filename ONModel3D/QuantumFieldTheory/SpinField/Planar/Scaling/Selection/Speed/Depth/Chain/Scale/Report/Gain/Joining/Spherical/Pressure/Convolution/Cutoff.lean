module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common cutoff for evaluating a finite mesh. The crude comparison below
is only used to obtain a bounded table. No uniform estimate uses its constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open MeasureTheory Set Real

variable {r : ℝ}

def allowance (s r : ℝ) : ℝ := ∫ _ in Ioc s r, Atlas.area.real Set.univ / s^4

theorem compare (hs : 0 < s) (r : ℝ) (g : Graph) :
    g.gap r ≤ g.gap s + allowance s r := by
  have hi := Atlas.Gap.integrable g.initial_pos g.point
  rcases le_total s r with h|h
  · unfold Mixed.Graph.gap Atlas.Gap.total
    rw [← Ioc_union_Ioc_eq_Ioc hs.le h,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc ((hi r).mono_set (Ioc_subset_Ioc_right h))
      ((hi r).mono_set (Ioc_subset_Ioc_left hs.le))]
    refine add_le_add le_rfl (setIntegral_mono_on
      ((hi r).mono_set (Ioc_subset_Ioc_left hs.le))
      (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc ?_)
    intro t ht
    exact div_le_div₀ measureReal_nonneg (measureReal_mono (Set.subset_univ _)) (pow_pos hs _)
      (pow_le_pow_left₀ hs.le ht.1.le _)
  rw [allowance,Ioc_eq_empty_of_le h,setIntegral_empty,add_zero]
  refine setIntegral_mono_set (hi s) ?_ (Filter.Eventually.of_forall (Ioc_subset_Ioc_right h))
  exact Filter.Eventually.of_forall fun t => div_nonneg measureReal_nonneg (by positivity)

variable (M : Model F)

def multiplier (s r : ℝ) :=
  exp (M.loss * gapRate F.ratio.val * allowance s r)

theorem ratio_bound (hs : 0 < s) (r : ℝ) (g : Graph) :
    |M.price r g / M.price s g| ≤ multiplier M s r := by
  rw [abs_of_pos (div_pos (M.price_pos _ _) (M.price_pos _ _)),div_le_iff₀ (M.price_pos _ _)]
  have h := mul_le_mul_of_nonneg_left (compare hs r g)
    (mul_pos M.loss_pos (gapRate_pos F.ratio.val)).le
  rw [Model.price,Model.price,multiplier,mul_left_comm (exp _) _ (exp _),← exp_add]
  have hc := M.cost_pos
  have hm := M.mark_pos
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  unfold Model.extent
  linarith only [h]

def reprice (hs : 0 < s) (r : ℝ) : N Graph →L[ℝ] N Graph :=
  N.push id (fun g => M.price r g / M.price s g) measurable_id
    ((M.measurable_price r).div (M.measurable_price s)) (show 0 ≤ multiplier M s r from (exp_pos _).le) (ratio_bound M hs r)

theorem reprice_raw (hs : 0 < s) (r : ℝ) (g : Graph) :
    reprice M hs r (M.raw s g) = M.raw r g := by
  rw [Model.raw,map_smul,reprice,N.push_dirac,smul_smul,mul_div_cancel₀ _ (M.price_pos _ _).ne']
  rfl

theorem reprice_pull (hs : 0 < s) (r : ℝ) : Pulls (reprice M hs r) :=
  fun T => ⟨N.pull id (fun g => M.price r g / M.price s g) measurable_id
    ((M.measurable_price r).div (M.measurable_price s)) (show 0 ≤ multiplier M s r from (exp_pos _).le) (ratio_bound M hs r) T,
      fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
