module

public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Reading a holomorphic wedge orbit at negative real time
introduces the factor i relative to its angular derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity

open Complex Filter
open scoped Topology

theorem axes {F : ℂ → ℂ} {f g : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (hF : DifferentiableAt ℂ F ((-t : ℝ) : ℂ))
    (hf : f =ᶠ[𝓝 t] fun x : ℝ => F ((-x : ℝ) : ℂ))
    (hg : g =ᶠ[𝓝 0] fun y : ℝ => F (((-t : ℝ) : ℂ) + y * I))
    (hd : HasDerivAt g d 0) : HasDerivAt f (I*d) t := by
  let z := ((-t : ℝ) : ℂ)
  have hv : HasDerivAt (fun w : ℂ => z + w * I) I ((0:ℝ):ℂ) := by
    simpa only [one_mul] using
      (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const I).const_add z)
  have he := hF.hasDerivAt.comp_of_eq ((0:ℝ):ℂ) hv (by simp [z])
  have hk : d = deriv F z * I := hd.unique (he.comp_ofReal.congr_of_eventuallyEq hg)
  have hh := hF.hasDerivAt.comp_ofReal.scomp t (hasDerivAt_id' t).neg
  rw [hk,← mul_assoc,mul_comm I,mul_assoc,I_mul_I,mul_neg_one]
  rw [neg_smul,one_smul] at hh
  exact hh.congr_of_eventuallyEq hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
