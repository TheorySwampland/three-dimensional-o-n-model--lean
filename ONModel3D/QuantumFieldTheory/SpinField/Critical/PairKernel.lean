module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap

/-! The coefficient of a pair depends only on its displacement.
An internal coordinate reflection kills unequal labels, and equal
labels cost at most the full dot correlation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem IsSpinSymmetric.coordinate_pair_zero (hs : IsSpinSymmetric ν)
    {i j : Fin N} (hij : i ≠ j) (x y : Site) :
    (∫ σ, (σ x).val i * (σ y).val j ∂ν.toMeasure) = 0 := by
  let V (k : Fin N) : ℝ ≃ₗᵢ[ℝ] ℝ :=
    if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N := LinearIsometryEquiv.piLpCongrRight 2 V
  have hc (x : Site) (k : Fin N) : Continuous fun σ : SpinConfiguration N => (σ x).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_spin N x)
  have he := hs.integral_rotate U (show Continuous fun σ : SpinConfiguration N =>
    (σ x).val i * (σ y).val j from (hc x i).mul (hc y j))
  have hu (σ : SpinConfiguration N) (a : Site) (k : Fin N) :
      (rotate U σ a).val k = V k ((σ a).val k) := rfl
  simp only [hu,V,ite_eq_left rfl,ite_eq_right hij.symm] at he
  change (∫ σ, -(σ x).val i * (σ y).val j ∂ν.toMeasure) = _ at he
  simp only [neg_mul,integral_neg] at he
  linarith

theorem spinMoment_pair_le (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (l : Fin 2 → Fin N) (d : Site) :
    spinMoment ν l ![0,d] ≤ spinTwoPoint ν d := by
  simp only [spinMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases h : l 0 = l 1
  · rw [h,hs.coordinate_pair ht,sub_zero]
    exact div_le_self (hg d) (by exact_mod_cast N.pos)
  · rw [hs.coordinate_pair_zero h]
    exact hg d

def pairDisplacement : Site × Site ≃ (Fin 2 → Site) where
  toFun p := ![p.1,p.1+p.2]
  invFun z := (z 0,z 1-z 0)
  left_inv p := by simp
  right_inv z := by funext i; fin_cases i <;> simp

theorem jointWeight_displacement (ht : IsTranslationInvariant ν) (a : Spacing)
    (l : Fin 2 → Fin N) (x d : Site) :
    jointWeight ν a l (pairDisplacement (x,d)) = jointWeight ν a l ![0,d] := by
  have he : pairDisplacement (x,d) = (fun z => x+z) ∘ ![0,d] := by
    funext i
    fin_cases i <;> simp [pairDisplacement]
  rw [he,jointWeight_reindex a l _ (ht x)]

def pairMass (ν : ProbabilityMeasure (SpinConfiguration N)) (b : Spacing)
    (l : Fin 2 → Fin N) (ψ : Point 2 → ℂ) : ℂ :=
  ∑ d ∈ box (meshRadius b), (jointWeight ν b l ![0,d] : ℂ) * ψ (latticePoint b.val d)

theorem pairMass_le (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hp : HasPositiveSpinMoments ν) (b : Spacing) (l : Fin 2 → Fin N)
    {ψ : Point 2 → ℂ} (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ‖pairMass ν b l ψ‖ ≤ 8 * b.val^3 := by
  let n := meshRadius b
  have hn : 0 < n := meshRadius_pos b
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  calc
    _ ≤ ∑ d ∈ box n, amplitude ν n ^ 2 * spinTwoPoint ν d := by
      apply norm_sum_le_of_le
      intro d _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp.jointWeight_nonneg _ _ _)]
      refine (mul_le_of_le_one_right (hp.jointWeight_nonneg _ _ _) (hψ _)).trans ?_
      exact mul_le_mul_of_nonneg_left (spinMoment_pair_le hs ht hp.twoPoint_nonneg l d)
        (sq_nonneg _)
    _ = ((n:ℝ)⁻¹)^3 := by
      rw [← Finset.mul_sum,inv_pow,← one_div,eq_div_iff (by positivity : (n:ℝ)^3 ≠ 0),
        mul_assoc,mul_comm _ ((n:ℝ)^3)]
      exact amplitude_sq_mul hp.twoPoint_nonneg hn
    _ ≤ (2*b.val)^3 := pow_le_pow_left₀ (by positivity) (inv_meshRadius_le b) 3
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
