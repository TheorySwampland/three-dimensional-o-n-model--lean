module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field
import Mathlib.Tactic.Ring

/-! Reindex the skew torus by the two cubic sheets. The total field
agrees exactly, and only the seam edges contribute to the energy error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open scoped InnerProductSpace
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical (SkewTorus skewProjection)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation (total)

variable {N : ℕ+} (k : ℕ) {i j : Fin 3} {ε : ℤ}

theorem sheetTotal_eq (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1) (e : Fin N)
    (η : PeriodicConfig N (SkewTorus k j)) :
    total e η = ∑ b : Fin 2, total e (fun x => η (sheetEquiv k hij hε (b,x))) := by
  rw [total,← Equiv.sum_comp (sheetEquiv k hij hε) (fun t => (η t).val e),Fintype.sum_prod_type]
  rfl

theorem sheetEnergy_le (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1)
    (η : PeriodicConfig N (SkewTorus k j)) :
    |torusEnergy (skewProjection k i j ε) η -
      ∑ b : Fin 2, torusEnergy (dyadicProjection k) (fun x => η (sheetEquiv k hij hε (b,x)))| ≤
      8 * (↑(2^(k+2) : ℕ) : ℝ)^2 := by
  let A (z : (Fin 2 × DyadicTorus k) × Fin 3) :=
    ⟪(η (sheetEquiv k hij hε z.1)).val,
      (η (sheetEquiv k hij hε z.1 + skewProjection k i j ε (Pi.single z.2 1))).val⟫_ℝ
  let B (z : (Fin 2 × DyadicTorus k) × Fin 3) :=
    ⟪(η (sheetEquiv k hij hε z.1)).val,
      (η (sheetEquiv k hij hε (z.1.1,z.1.2 + dyadicProjection k (Pi.single z.2 1)))).val⟫_ℝ
  have ha : torusEnergy (skewProjection k i j ε) η = ∑ z, A z := by
    rw [torusEnergy,Fintype.sum_prod_type A]
    exact (Equiv.sum_comp (sheetEquiv k hij hε) (fun t => ∑ l : Fin 3,
      ⟪(η t).val,(η (t + skewProjection k i j ε (Pi.single l 1))).val⟫_ℝ)).symm
  have hb : (∑ b : Fin 2, torusEnergy (dyadicProjection k)
      (fun x => η (sheetEquiv k hij hε (b,x)))) = ∑ z, B z := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    rfl
  have he : (∑ z ∈ sheetSeam k i j, (A z - B z)) = ∑ z, (A z - B z) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    rintro ⟨p,l⟩ _ hp
    dsimp only [A,B]
    rw [sheetEquiv_step k hij hε p l hp,sub_self]
  have hinner (u v : Spin N) : |⟪u.val,v.val⟫_ℝ| ≤ 1 := by
    simpa only [norm_eq_of_mem_sphere,mul_one] using abs_real_inner_le_norm u.val v.val
  rw [ha,hb,← Finset.sum_sub_distrib,← he]
  calc
    _ ≤ ∑ _z ∈ sheetSeam k i j, (2 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      exact (abs_sub _ _).trans ((add_le_add (hinner _ _) (hinner _ _)).trans_eq (by norm_num))
    _ = ((sheetSeam k i j).card : ℝ) * 2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (↑(4 * (2^(k+2))^2 : ℕ) : ℝ) * 2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_sheetSeam_le k i j)) zero_le_two
    _ = _ := by push_cast; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
