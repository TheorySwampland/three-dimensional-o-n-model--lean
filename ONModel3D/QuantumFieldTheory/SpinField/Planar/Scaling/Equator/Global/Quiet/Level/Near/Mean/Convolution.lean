module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mean.Limit
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-! Commutativity of convolution as a Bochner integral in L¹.
Averages of translated tests can thus be taken before or after
evaluation by a magnetic first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mean

open Critical MeasureTheory Set Filter
open QFTInfra.Foundation (Point)
open scoped Topology ENNReal

local notation "P" => Point 2

variable {f g : P → ℝ}

def slide (F : Space) (x : P) : Space :=
  Lp.compMeasurePreserving _ (measurePreserving_sub_right volume x) F

theorem slide_ae (hf : Integrable f) (x : P) :
    ⇑(slide (hf.toL1 _) x) =ᵐ[volume] fun y => f (y-x) := by
  have h := measurePreserving_sub_right volume x
  exact (Lp.coeFn_compMeasurePreserving _ h).trans
    (h.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1)

theorem slide_continuous (F : Space) : Continuous (slide F) := by
  let g : C(P × P, P) := ⟨fun z => z.2-z.1,by fun_prop⟩
  exact (continuous_const (y := F)).compMeasurePreservingLp g.curry.continuous
    (fun x => measurePreserving_sub_right volume x) ENNReal.one_ne_top

theorem slide_norm (F : Space) (x : P) : ‖slide F x‖ = ‖F‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sub_right volume x)).norm_map _

theorem slide_zero (F : Space) : slide F 0 = F := by
  refine Lp.ext ((Lp.coeFn_compMeasurePreserving F (measurePreserving_sub_right volume (0:P))).trans ?_)
  exact .of_forall fun y => congrArg F (sub_zero y)

theorem slide_integrable (hf : Integrable f) (G : Space) :
    Integrable (fun x => f x • slide G x) := by
  refine (hf.norm.mul_const ‖G‖).mono'
    (hf.aestronglyMeasurable.smul (slide_continuous G).aestronglyMeasurable) ?_
  exact .of_forall fun x => by rw [norm_smul,slide_norm]

def convolution (f : P → ℝ) (G : Space) := ∫ x, f x • slide G x

private def restrictMap (s : Set P) : Functional :=
  L1.integralCLM.comp (LpToLpRestrictCLM P ℝ ℝ volume 1 s)

private theorem restrict_apply (s : Set P) (F : Space) :
    restrictMap s F = ∫ x in s, F x := by
  rw [restrictMap,ContinuousLinearMap.comp_apply,← L1.integral_eq,L1.integral_eq_integral]
  exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s F)

theorem convolution_set (hf : Integrable f) (hg : Integrable g) (s : Set P) :
    (∫ y in s, convolution f (hg.toL1 _) y) = ∫ y in s, ∫ x, f x * g (y-x) := by
  have hp : Integrable (Function.uncurry (fun x y => f x * g (y-x)))
      (volume.prod (volume.restrict s)) := by
    have he := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
      (hf.mul_prod hg)
    have he' := he.integrableOn (s := (univ : Set P) ×ˢ s)
    rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at he'
    exact he'
  rw [← restrict_apply,convolution,← (restrictMap s).integral_comp_comm (slide_integrable hf _),
    ← integral_integral_swap hp]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [map_smul,restrict_apply,smul_eq_mul,integral_const_mul]
  exact congrArg (f x * ·) (integral_congr_ae (ae_restrict_of_ae (slide_ae hg x)))

theorem convolution_comm (hf : Integrable f) (hg : Integrable g) :
    convolution f (hg.toL1 _) = convolution g (hf.toL1 _) := by
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (memLp_one_iff_integrable.mp (Lp.memLp _)) (memLp_one_iff_integrable.mp (Lp.memLp _))
    (fun s _ _ => ?_))
  rw [convolution_set hf hg,convolution_set hg hf]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← integral_sub_left_eq_self (fun x => f x * g (y-x)) volume y]
  simp only [sub_sub_cancel,mul_comm]

theorem exchange (φ : Functional) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, f x * eval φ (fun y => g (y-x))) =
      ∫ x, g x * eval φ (fun y => f (y-x)) := by
  have he {a b : P → ℝ} (ha : Integrable a) (hb : Integrable b) :
      (∫ x, a x * eval φ (fun y => b (y-x))) = φ (convolution a (hb.toL1 _)) := by
    rw [convolution,← φ.integral_comp_comm (slide_integrable ha _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    have hv : Integrable (fun y => b (y-x)) := (measurePreserving_sub_right volume x).integrable_comp_of_integrable hb
    have hh : hv.toL1 _ = slide (hb.toL1 _) x :=
      Lp.ext (hv.coeFn_toL1.trans (slide_ae hb x).symm)
    rw [map_smul,smul_eq_mul,apply φ hv,hh]
  rw [he hf hg,he hg hf,convolution_comm hf hg]

theorem eval_slide (φ : Functional) (hf : Integrable f) (x : P) :
    eval φ (fun y => f (y-x)) = φ (slide (hf.toL1 _) x) := by
  have hv : Integrable (fun y => f (y-x)) := (measurePreserving_sub_right volume x).integrable_comp_of_integrable hf
  rw [apply φ hv]
  exact congrArg φ (Lp.ext (hv.coeFn_toL1.trans (slide_ae hf x).symm))

theorem slide_bound (φ : Functional) (hf : Integrable f) (x : P) :
    |eval φ (fun y => f (y-x)) - eval φ f| ≤ ‖φ‖ * ∫ y, |f (y-x) - f y| := by
  have hv : Integrable (fun y => f (y-x)) := (measurePreserving_sub_right volume x).integrable_comp_of_integrable hf
  rw [← sub φ hv hf]
  exact norm φ (hv.sub hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mean
end
