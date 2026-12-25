module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction.Multiplet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Density
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.WickEntry

/-! The same multiplier changes the Euclidean law, the Schwinger moments and
the boundary values of the joint Wightman distributions. Tensor density and
Wick uniqueness compare arbitrary reconstructions on the full test space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Critical.Interaction MeasureTheory QFTInfra.WightmanAxiom

variable {μ : FieldLaw 2} {M T : MomentFamily 2} {W V : JointDistribution 2 (Fin 2)}

/-- Product tests determine all Euclidean distributions, including contacts.
The tube identity then determines every ordered Wightman entry. -/
theorem reconstructs_unique (h : Reconstructs μ M W) (g : Reconstructs μ T V) : W = V := by
  obtain rfl := h.1.unique g.1
  exact Critical.Reconstruction.joint_wick_unique h.2.2.1 g.2.2.1

private theorem wick_smul (h : IsJointWickPair M W) (c : Spacing) :
    IsJointWickPair (N := 2) (fun n l => (c.val : ℂ) ^ n • M n l)
      (fun n l => (c.val : ℂ) ^ n • W n l) := by
  intro n l
  obtain ⟨F, hd, hg, hb, he⟩ := h n l
  refine ⟨fun z => (c.val : ℂ) ^ n * F z, hd.const_mul _, ?_, ?_, ?_⟩
  · intro K hK hs
    obtain ⟨C, p, hC, hbound⟩ := hg K hK hs
    refine ⟨c.val ^ n * C, p, mul_pos (pow_pos c.property _) hC, fun x y hy => ?_⟩
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg c.property.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound x y hy) (pow_nonneg c.property.le _)
  · intro f η hη
    simp only [mul_assoc, integral_const_mul, smul_apply, smul_eq_mul]
    exact (hb f η hη).const_mul _
  · intro f
    obtain ⟨hi, ht⟩ := he f
    simp only [mul_assoc, integral_const_mul, smul_apply, smul_eq_mul, ht, and_true]
    exact hi.const_mul _

/-- A positive change of unit acts in degree n by the same factor in both
signatures, for all label lists. -/
theorem reconstructs_smul (h : Reconstructs μ M W) (c : Spacing) :
    Reconstructs (μ.map (fun ω => c.val • ω)) (fun n l => (c.val : ℂ) ^ n • M n l)
      (fun n l => (c.val : ℂ) ^ n • W n l) := by
  obtain ⟨hm, ho, hw, hv, hz⟩ := h
  refine ⟨?_, osMultiplet_smul ho c, wick_smul hw c, wightmanMultiplet_smul hv c, ?_⟩
  · intro n l f
    obtain ⟨hi, t, ht, he⟩ := hm n l f
    refine ⟨integrable_map_smul μ c.val _ hi, t, ht, ?_⟩
    simp only [smul_apply, smul_eq_mul, he, mixedMoment_map_smul, Complex.ofReal_mul,
      Complex.ofReal_pow]
  · intro i
    exact smul_eq_zero_of_right ((c.val : ℂ) ^ 1) (hz i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
end
