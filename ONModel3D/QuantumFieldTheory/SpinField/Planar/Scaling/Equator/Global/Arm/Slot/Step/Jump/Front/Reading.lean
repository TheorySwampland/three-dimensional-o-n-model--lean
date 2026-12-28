module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Sweep
import Mathlib.Tactic.Linarith

/-! # Mixed integration in the moving strip

The infinite-depth entropy difference is the integral in
displacement of the central row readings. Measurability and
integrability hold for arbitrary rows in the same frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

open TwoSided (inside_bound measurable_inside)

def density (S : Finset Sweep.Site → ℝ) (R : ℝ) (g : ℝ → ℝ) (t y : ℝ) :=
  TwoSided.inside S (lane R g t) (Complex.mk (translate R g t y) y)

def total (S : Finset Sweep.Site → ℝ) (R : ℝ) (g : ℝ → ℝ) (t r : ℝ) :=
  ∫ y in Ioo (-r) r, density S R g t y

theorem measurable_density (S : Finset Sweep.Site → ℝ) (R : ℝ) (hg : Measurable g) :
    Measurable (Function.uncurry (density S R g)) := by
  have h := translate_measurable R hg
  refine measurable_inside S (K := fun p : ℝ × ℝ => lane R g p.1)
    (f := fun p => Complex.mk (translate R g p.1 p.2) p.2) ?_ ?_
  · exact (measurableSet_lt
      (Complex.continuous_im.abs.measurable.comp measurable_snd) measurable_const).inter
      (measurableSet_lt
        (h.comp ((measurable_fst.comp measurable_fst).prodMk
          (Complex.measurable_im.comp measurable_snd))) (Complex.measurable_re.comp measurable_snd))
  exact Complex.measurableEquivRealProd.symm.measurable.comp (h.prodMk measurable_snd)

theorem row_integrable (hb : SiteBound S b) (hg : Measurable g) (R t r : ℝ) :
    IntegrableOn (density S R g t) (Ioo (-r) r) := by
  have h₀ : Measurable (fun y : ℝ => (t,y)) := measurable_const.prodMk measurable_id'
  have h := (measurable_density S R hg).comp h₀
  simp only [Function.comp_def,Function.uncurry] at h
  exact Integrable.of_bound h.aestronglyMeasurable b (.of_forall fun _ => by
    rw [Real.norm_eq_abs]
    exact inside_bound hb _ _)

theorem integrable_total (hb : SiteBound S b) (hg : Measurable g) (R e r : ℝ) :
    IntegrableOn (fun t => total S R g t r) (Ioo (-e) e) :=
  (on_rectangle (measurable_density S R hg) (fun _ _ => inside_bound hb _ _) e r).integral_prod_left

theorem action_eq (hb : SiteBound S b) (hg : Simple R e g) :
    action S R e g = ∫ t in Ioo (-e) e, total S R g t R := by
  refine Eq.trans ?_ (disintegrate hg (measurable_density S R hg.measurable)
    (fun _ _ => inside_bound hb _ _))
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (window_moving hg).measurable] with z hz
  have h : translate R g (mark g z) z.im = z.re := by
    rw [translate,ite_eq_left hz.1,mark,sub_sub_cancel]
  rw [density,h]

theorem reflect (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ t in Ioo (-r) r, f (-t)) = ∫ t in Ioo (-r) r, f t := by
  have h : -r ≤ r := by linarith only [hr]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le h,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_neg,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end
