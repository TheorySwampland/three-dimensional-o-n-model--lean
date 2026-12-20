module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Domination

/-! Relating the multicomponent Dirichlet energy to the original exchange
interaction and the normalized probability law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Periodic

variable {N : ℕ+} {k : ℕ} {β : ℝ}

def energy (h : Fields N k) : ℝ := ∑ j, isingTorusDirichlet (h j)

def pairing (h : Fields N k) (η : Config N k) : ℝ :=
  ∑ j, isingTorusDirichletBilinear (h j) (component η j)

theorem energy_nonneg (h : Fields N k) : 0 ≤ energy h :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem continuous_pairing (h : Fields N k) : Continuous (pairing h) :=
  continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_component j x).sub (continuous_component j (x + isingTorusStep i)))

theorem energy_shift (h : Fields N k) (u : ℝ) (η : Config N k) :
    energy (component η + u • h) = energy (component η) +
      2 * u * pairing h η + u ^ 2 * energy h := by
  unfold energy pairing
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.add_apply,Pi.smul_apply,isingTorusDirichlet_add,isingTorusDirichlet_smul,
    isingTorusDirichletBilinear_symm,isingTorusDirichletBilinear_smul_left]
  ring

theorem energy_component (η : Config N k) :
    energy (component η) =
      2 * (3 * (Fintype.card (DyadicTorus k) : ℝ) - torusEnergy (dyadicProjection k) η) := by
  have hb (x : DyadicTorus k) (i : Fin 3) :
      (∑ j, (component η j x - component η j (x + isingTorusStep i)) *
        (component η j x - component η j (x + isingTorusStep i))) =
        2 * (1 - ⟪(η x).val,(η (x + dyadicProjection k (Pi.single i 1))).val⟫_ℝ) := by
    rw [dyadicProjection_step]
    let y := x + isingTorusStep i
    have he : (∑ j, (component η j x - component η j y) * (component η j x - component η j y)) =
        ‖(η x).val - (η y).val‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
      simp only [Real.inner_apply,PiLp.sub_apply]
      rfl
    rw [he,norm_sub_sq_real,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere]
    change (1:ℝ)^2 - 2 * ⟪(η x).val,(η y).val⟫_ℝ + 1^2 =
      2 * (1 - ⟪(η x).val,(η y).val⟫_ℝ)
    ring
  unfold energy isingTorusDirichlet isingTorusDirichletBilinear
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : DyadicTorus k, ∑ i : Fin 3,
        2 * (1 - ⟪(η x).val,(η (x + dyadicProjection k (Pi.single i 1))).val⟫_ℝ) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => hb x i)
    _ = _ := by
      simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,mul_one,Fintype.card_fin,torusEnergy]
      push_cast
      ring

theorem shiftedWeight_eq_exp (β : ℝ) (h : Fields N k) (η : Config N k) :
    shiftedWeight β h η = Real.exp (-(β/2) * energy (component η + h)) := by
  rw [shiftedWeight,← Real.exp_sum,← Finset.mul_sum]
  rfl

def zeroFactor (k : ℕ) (β : ℝ) : ℝ :=
  Real.exp (-β * (3 * (Fintype.card (DyadicTorus k) : ℝ)))

theorem shiftedWeight_zero (β : ℝ) (η : Config N k) :
    shiftedWeight β 0 η = torusWeight β (dyadicProjection k) η * zeroFactor k β := by
  rw [shiftedWeight_eq_exp,add_zero,energy_component,torusWeight,zeroFactor,← Real.exp_add]
  congr 1
  ring

theorem shiftedPartition_zero (N : ℕ+) (k : ℕ) (β : ℝ) :
    shiftedPartition β (0 : Fields N k) =
      torusPartition N β (dyadicProjection k) * zeroFactor k β := by
  simp only [shiftedPartition,shiftedWeight_zero,integral_mul_const,torusPartition]

theorem shiftedPartition_zero_pos (N : ℕ+) (k : ℕ) (β : ℝ) :
    0 < shiftedPartition β (0 : Fields N k) := by
  rw [shiftedPartition_zero]
  exact mul_pos (torusPartition_pos _ _ _) (Real.exp_pos _)

theorem integral_shiftedWeight_zero (β : ℝ) (F : Config N k → ℝ) :
    (∫ η, F η * shiftedWeight β 0 η ∂spinProduct N (DyadicTorus k)) =
      (∫ η, F η ∂(torusLaw N β (dyadicProjection k)).toMeasure) *
        shiftedPartition β (0 : Fields N k) := by
  simp only [shiftedWeight_zero,← mul_assoc,integral_mul_const,integral_torusLaw,
    shiftedPartition_zero]
  rw [div_mul_cancel₀ _ (torusPartition_pos _ _ _).ne']

end Periodic

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
