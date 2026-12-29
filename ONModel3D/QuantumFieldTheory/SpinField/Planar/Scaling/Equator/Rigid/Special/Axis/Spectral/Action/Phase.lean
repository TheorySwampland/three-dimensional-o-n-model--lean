module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Weight
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Isometric multiplication by a linear phase -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

private noncomputable def twist (b x : ℝ) : ℂ := Complex.exp (Complex.I * (b:ℂ) * (x:ℂ))

private theorem unit (b x : ℝ) : ‖twist b x‖ = 1 := by
  simp [twist,Complex.norm_exp]

private theorem belongs (q b : ℝ) (F : Lp ℂ 2 (weight q)) :
    MemLp (fun x => twist b x * F x) 2 (weight q) := by
  have hc : Continuous (twist b) := by unfold twist; fun_prop
  refine (Lp.memLp F).congr_norm (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)) ?_
  exact .of_forall fun x => by rw [norm_mul,unit,one_mul]

noncomputable def phase (q b : ℝ) : Lp ℂ 2 (weight q) →ₗᵢ[ℂ] Lp ℂ 2 (weight q) where
  toFun F := (belongs q b F).toLp _
  map_add' F G := by
    refine Lp.ext ?_
    filter_upwards [(belongs q b (F+G)).coeFn_toLp,(belongs q b F).coeFn_toLp,
      (belongs q b G).coeFn_toLp,Lp.coeFn_add F G,
      Lp.coeFn_add ((belongs q b F).toLp _) ((belongs q b G).toLp _)] with x ht hf hg ha hb
    simp only [ht,hb,ha,hf,hg,Pi.add_apply,mul_add]
  map_smul' c F := by
    refine Lp.ext ?_
    filter_upwards [(belongs q b (c • F)).coeFn_toLp,(belongs q b F).coeFn_toLp,
      Lp.coeFn_smul c F,Lp.coeFn_smul c ((belongs q b F).toLp _)] with x ht hf ha hb
    simp only [RingHom.id_apply,ht,hb,ha,hf,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  norm_map' F := by
    refine Lp.norm_eq_norm_of_ae_eq ?_
    filter_upwards [(belongs q b F).coeFn_toLp] with x hx
    exact (congrArg norm hx).trans ((norm_mul _ _).trans (by rw [unit,one_mul]))

theorem phase_apply (q b : ℝ) (F : Lp ℂ 2 (weight q)) :
    ⇑(phase q b F) =ᵐ[weight q] fun x =>
      Complex.exp (Complex.I * (b:ℂ) * (x:ℂ)) * F x :=
  (belongs q b F).coeFn_toLp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
