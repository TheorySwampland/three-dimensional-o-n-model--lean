module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.ShiftDerivativeLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Apply an arbitrary continuous real linear functional to a translated
Schwartz test. Differentiation in the translation variable gives the
corresponding test derivative with the same sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter QFTInfra.Foundation LineDeriv
open Critical (RealTest)
open Newton (Space)
open scoped Topology

def shifted (x : Space) (g : RealTest) : RealTest := g.compSubConstCLM ℝ (-x.ofLp)

theorem shifted_apply (x : Space) (g : RealTest) (y : Point 2) :
    shifted x g y = g (y + x.ofLp) := by
  rw [shifted,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add]

theorem continuous_shifted (g : RealTest) : Continuous (fun x => shifted x g) :=
  (continuous_real_shift g).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous

variable (L : RealTest →L[ℝ] ℝ) (g : RealTest)

private def pointDerivative (x : Point 2) : Point 2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => L ((∂_{h} g : RealTest).compSubConstCLM ℝ (-x))
      map_add' := fun a b => by rw [lineDerivOp_left_add,map_add,map_add]
      map_smul' := fun a b => by rw [lineDerivOp_left_smul,map_smul,map_smul]; rfl }

private theorem hasFDerivAt_point (x : Point 2) :
    HasFDerivAt (fun y => L (g.compSubConstCLM ℝ (-y))) (pointDerivative L g x) x := by
  have hd : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' x 0 (sub_self x)
  let A := L.comp (SchwartzMap.compSubConstCLM ℝ (-x))
  have ha := (A.continuous.tendsto 0).comp ((tendsto_shift_remainder g).comp hd)
  rw [map_zero,tendsto_zero_iff_norm_tendsto_zero] at ha
  rw [hasFDerivAt_iff_tendsto]
  refine ha.congr fun y => ?_
  simp only [Function.comp_apply,map_smul,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr (norm_nonneg _)),map_sub A]
  simp only [A,ContinuousLinearMap.comp_apply,SchwartzMap.compSubConstCLM_comp,
    show -(y-x) + -x = -y by abel]
  rfl

private theorem contDiff_point (n : ℕ) :
    ContDiff ℝ n (fun y => L (g.compSubConstCLM ℝ (-y))) := by
  induction n generalizing g with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact L.continuous.comp (continuous_real_shift g)
  | succ n ih =>
    refine contDiff_succ_iff_hasFDerivAt.mpr ⟨pointDerivative L g,?_,hasFDerivAt_point L g⟩
    exact contDiff_clm_apply_iff.mpr (fun h => ih (∂_{h} g))

theorem smooth_shifted : ContDiff ℝ 2 (fun x => L (shifted x g)) := by
  have hc := contDiff_point L g 2
  norm_num at hc
  exact hc.comp (EuclideanSpace.equiv (Fin 3) ℝ).contDiff

theorem slope_shifted (i : Fin 3) :
    Newton.slope (fun x => L (shifted x g)) i =
      fun x => L (shifted x (∂_{(Pi.single i 1 : Point 2)} g)) := by
  funext x
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have h := (hasFDerivAt_point L g (e x)).comp x e.hasFDerivAt
  exact congrArg (fun T : Space →L[ℝ] ℝ => T (Newton.axis i)) h.fderiv

theorem laplacian_shifted (x : Space) :
    Newton.laplacian (fun z => L (shifted z g)) x = - L (shifted x (negativeLaplace g)) := by
  simp only [Newton.laplacian,Newton.divField,slope_shifted]
  simp only [negativeLaplace,shifted,map_neg,map_sum,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
