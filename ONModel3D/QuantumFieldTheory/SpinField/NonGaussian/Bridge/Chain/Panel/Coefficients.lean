module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Reading

/-! The coefficient normalization used by the probe operators is the characteristic line of twice the real magnetic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty I]
  {W : J → I → ℝ} {U S : Finset J} {q r : I → ℝ}

variable [DecidableEq I] {E : Type} [Fintype E] {g : Graph I E} {w : I → ℝ} {k : ℕ}

open StatisticalMechanics.LeeYang (mean projection)
open LeeYang Truncation Projection

omit [Nonempty I] in
theorem packed (g : Graph I E) (w q : I → ℝ) :
    pack (power g w q) = charCoeff (fun k => mean (LY.energy g q)
      (fun σ => projection (fun x => 2*Projection.profile w q x) 0 σ ^ k)) := by
  funext k
  rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · rw [show k = 2*j by omega,pack_even,charCoeff_even]
    apply congrArg (_ * ·)
    have hp (σ : I → Spin 2) :
        projection (fun x => 2*Projection.profile w q x) 0 σ ^ (2*j) =
        4^j * (projection (Projection.profile w q) 0 σ ^ (2*j)) := by
      have he : projection (fun x => 2*Projection.profile w q x) 0 σ =
          2*projection (Projection.profile w q) 0 σ := by
        simp only [projection,Finset.mul_sum,mul_assoc]
      rw [he,mul_pow,pow_mul (2:ℝ),show (2:ℝ)^2 = 4 by norm_num]
    simp_rw [momentCoeff,hp,StatisticalMechanics.LayerBridge.Capacity.mean_const_mul]
    rw [show mean (LY.energy g q)
      (fun σ => projection (Projection.profile w q) 0 σ ^ (2*j)) = moments g w q (2*j) from rfl]
    have h := coeff_eq g w q j
    rw [momentCoeff] at h
    rw [mul_div_assoc,h,power]
    field_simp
  rw [show k = 2*j+1 by omega,pack_odd,charCoeff_odd]

omit [Nonempty I] in
theorem packed_split (g : Graph I E) (hw : 0 ≤ w) (q : I → ℝ) :
    pack (power g w q) ∈ splitClosure := by
  rw [packed]
  exact (approximation_of_admits (LY.admits g q)
    (fun i => mul_nonneg zero_le_two (profile_nonneg hw q i))).coeff

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel
end
