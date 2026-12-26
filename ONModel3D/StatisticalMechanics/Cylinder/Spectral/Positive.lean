module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Kernel
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! The zero turn identifies the transfer with a positive ferromagnetic
layer kernel. Its continuous quadratic form extends to the Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

open FixedCenter.Large

theorem positive (N L : ℕ+) (hβ : 0 ≤ β) :
    Large.Charge.Positive (law N L) (Large.Charge.op (law N L) (K N L β)) := by
  let turn : Charge.Turn N := ⟨0, by simp, by simp⟩
  rw [← Extension.twisted_zero N L β turn]
  have h := Charge.layerKernel_positive (V := Extension.potential N L β) hβ
    (fun _ => turn) (fun _ => 0)
  simp only [Charge.layerKernel,Complex.ofReal_zero] at h
  exact h

theorem positive_T (N L : ℕ+) (hβ : 0 ≤ β) : (T N L β).IsPositive := by
  refine ⟨Vacuum.symmetric N L β,fun x => ?_⟩
  change 0 ≤ (⟪T N L β x,x⟫_ℂ).re
  refine (Vacuum.lift_dense N L).induction_on x ?_ fun f => ?_
  · exact isClosed_le continuous_const
      (Complex.continuous_re.comp ((T N L β).continuous.inner continuous_id))
  rw [Vacuum.T_lift, Vacuum.inner_lift]
  have hp := positive N L hβ
  exact (hp.symm f f) ▸ hp.nonneg f

theorem energy_nonneg (h : IsVacuumValue N L β b) (he : level N L β b E ≠ ⊥) :
    0 ≤ E := by
  obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  have hi : b * Real.exp (-E) ≤ b := h.2.2 ⟨f,hn,Vacuum.mem_eigenspace.mp hf⟩
  exact neg_nonpos.mp (Real.exp_le_one_iff.mp (le_of_mul_le_mul_left
    (hi.trans_eq (mul_one b).symm) h.1))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
