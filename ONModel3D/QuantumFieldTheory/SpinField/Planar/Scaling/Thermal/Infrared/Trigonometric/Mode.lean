module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin.Threshold
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Fourier integrals of a radial orbit satisfy the angular generator
equations. The derivative is taken against a single finite word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric

open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Insertion.Radial MeasureTheory Real
open scoped InnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ} {x : Space G Δ}
    {W : Submodule ℝ (Space G Δ)} {f : ℝ → ℝ}

theorem axis_distinct : (0:Fin 3) ≠ 1 := by decide

def coefficient (x : Space G Δ) (f : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..2*π, f t • turn G Δ 0 1 t x

theorem coefficient_mem (hc : G.IsConformal (fun _ => Δ)) (hf : Continuous f)
    (hW : IsClosed (W : Set (Space G Δ))) (hu : ∀ t, turn G Δ 0 1 t x ∈ W) :
    coefficient x f ∈ W := by
  let _ : CompleteSpace ↥W := hW.completeSpace_coe
  let u : ℝ → W := fun t => ⟨f t • turn G Δ 0 1 t x,W.smul_mem _ (hu t)⟩
  have h : Continuous u := Continuous.subtype_mk
    (hf.smul (turn_continuous hc axis_distinct x)) _
  have he := W.subtypeL.intervalIntegral_comp_comm (h.intervalIntegrable 0 (2*π) (μ := volume))
  change (∫ t in (0:ℝ)..2*π, W.subtypeL (u t)) ∈ W
  rw [he]
  exact Subtype.property _

theorem coefficient_inner (hc : G.IsConformal (fun _ => Δ)) (hf : Continuous f)
    (x y : Space G Δ) :
    ⟪coefficient x f,y⟫_ℝ = ∫ t in (0:ℝ)..2*π, f t * ⟪turn G Δ 0 1 t x,y⟫_ℝ := by
  have hi : IntervalIntegrable (fun t => f t • turn G Δ 0 1 t x) volume 0 (2*π) := (hf.smul (turn_continuous hc axis_distinct x)).intervalIntegrable
    0 (2*π) (μ := volume)
  let L := innerSL ℝ y
  rw [real_inner_comm]
  change L (∫ t in (0:ℝ)..2*π, f t • turn G Δ 0 1 t x) = _
  rw [← L.intervalIntegral_comp_comm hi]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change ⟪y,f t • turn G Δ 0 1 t x⟫_ℝ = _
  rw [real_inner_smul_right,real_inner_comm]

theorem test_deriv (hc : G.IsConformal (fun _ => Δ)) (x : Space G Δ) (w : Word) (t : ℝ) :
    HasDerivAt (fun s => ⟪turn G Δ 0 1 s x,vector G Δ w⟫_ℝ)
      (-⟪turn G Δ 0 1 t x,Word.M G Δ 0 1 w⟫_ℝ) t := by
  have hd := turn_deriv_lift hc axis_distinct (raw w)
  rw [lift_raw,M₀,lin_raw] at hd
  have he := (turn_at hc axis_distinct hd (-t)).scomp_of_eq t (hasDerivAt_id' t).neg rfl
  rw [neg_smul,one_smul] at he
  have hh := (hasDerivAt_const t x).inner ℝ he
  rw [inner_zero_left,add_zero,inner_neg_right,← turn_adjoint hc axis_distinct] at hh
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    turn_adjoint hc axis_distinct s x (vector G Δ w))

theorem coefficient_speed (hc : G.IsConformal (fun _ => Δ)) (x : Space G Δ)
    {g : ℝ → ℝ} {a : ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : f (2*π) = f 0) (hd : ∀ t, HasDerivAt f (a * g t) t) :
    Spin.Speed (coefficient x f) (a • coefficient x g) := by
  intro w
  let v := fun t => ⟪turn G Δ 0 1 t x,vector G Δ w⟫_ℝ
  let b := fun t => ⟪turn G Δ 0 1 t x,Word.M G Δ 0 1 w⟫_ℝ
  have hv : Continuous v := (turn_continuous hc axis_distinct x).inner continuous_const
  have hb : Continuous b := (turn_continuous hc axis_distinct x).inner continuous_const
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f) (v := v) (u' := fun s => a * g s) (v' := fun s => -b s)
    hf.continuousOn hv.continuousOn (fun t _ => hd t) (fun t _ => test_deriv hc x w t)
    ((continuous_const.mul hg).intervalIntegrable 0 (2*π)) (hb.neg.intervalIntegrable _ _)
  have ht : v (2*π) = v 0 := by
    simp only [v,turn_period hc axis_distinct,turn_zero hc axis_distinct]
  simp only [he,ht,sub_self,zero_sub,mul_neg,intervalIntegral.integral_neg,
    mul_assoc,intervalIntegral.integral_const_mul,neg_inj] at hh
  rw [real_inner_smul_left,coefficient_inner hc hf,coefficient_inner hc hg]
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric
end
