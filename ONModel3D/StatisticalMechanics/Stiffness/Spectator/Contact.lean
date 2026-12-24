module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.First
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Fourth

/-! The number of passages of one edge. For the loops of the rotated plane it is at
most the contact energy of the plane, and for the loops of the third colour it is at
least the energy of the third component -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

theorem exp_sub_one_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : q ≤ Real.exp q - 1 ∧
    Real.exp q - 1 ≤ q + q ^ 2 * Real.exp 1 := by
  have h2 := exp_second q
  have h3 : Real.exp |q| ≤ Real.exp 1 := Real.exp_le_exp.mpr (by rwa [abs_of_nonneg h0])
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg q)
  exact ⟨by linarith [Real.add_one_le_exp q],by linarith⟩

variable {I : Type} [Fintype I] {N : ℕ+}

/-- The partition function of a perturbed energy to first order. -/
theorem exists_partition_bounds {H X : (I → Spin N) → ℝ} (hH : Continuous H) (hX : Continuous X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      partition H + q * (partition H * mean H X) - q ^ 2 * C ≤
          partition (fun σ => H σ + (Real.exp q - 1) * X σ) ∧
        partition (fun σ => H σ + (Real.exp q - 1) * X σ) ≤
          partition H + q * (partition H * mean H X) + q ^ 2 * C := by
  have hZ : 0 < partition H := LeeYang.partition_pos hH
  let e := Real.exp 1
  have he : 1 ≤ e := Real.one_le_exp zero_le_one
  have hY : Continuous fun σ => X σ ^ 2 * Real.exp (e ^ 2 * |X σ|) :=
    (hX.pow 2).mul (continuous_const.mul hX.abs).rexp
  let D := mean H fun σ => X σ ^ 2 * Real.exp (e ^ 2 * |X σ|)
  have hD : 0 ≤ D := (LayerBridge.Capacity.mean_const hH 0).symm.trans_le
    (LayerBridge.Capacity.mean_mono hH continuous_const hY fun σ => by positivity)
  let m := mean H X
  let C := partition H * (e * |m| + (1 + e) ^ 2 * D)
  have hC : 0 ≤ C := by positivity
  refine ⟨C,hC,fun q h0 h1 => ?_⟩
  let z := Real.exp q - 1
  obtain ⟨hz1,hz2⟩ := exp_sub_one_le h0 h1
  have hz0 : 0 ≤ z := h0.trans hz1
  have hq2 : q ^ 2 ≤ q := by nlinarith
  have hz3 : z ≤ q * (1 + e) := by
    have := mul_le_mul_of_nonneg_right hq2 (zero_le_one.trans he)
    simp only [z]
    linarith
  have hz4 : z ≤ e ^ 2 := by
    have h2 : z ≤ e := (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr h1)
    nlinarith
  have hzm : |z * m - q * m| ≤ q ^ 2 * (e * |m|) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hz1)]
    calc
      _ ≤ q ^ 2 * e * |m| := mul_le_mul_of_nonneg_right
        (by linarith [show z ≤ q + q ^ 2 * e from hz2]) (abs_nonneg _)
      _ = _ := by ring
  have hzD : z ^ 2 * D ≤ q ^ 2 * ((1 + e) ^ 2 * D) := by
    calc
      _ ≤ (q * (1 + e)) ^ 2 * D := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz0 hz3 2) hD
      _ = _ := by ring
  have hF : Continuous fun σ => Real.exp (z * X σ) := (continuous_const.mul hX).rexp
  have hp : partition (fun σ => H σ + z * X σ) = mean H (fun σ => Real.exp (z * X σ)) * partition H := by
    rw [mean, div_mul_cancel₀ _ hZ.ne', partition]
    exact integral_congr_ae (.of_forall fun σ => (Real.exp_add _ _).trans (mul_comm _ _))
  have hl : 1 + z * m ≤ mean H (fun σ => Real.exp (z * X σ)) := by
    have h2 := LayerBridge.Capacity.mean_mono hH (F := fun σ => 1 + z * X σ)
      (continuous_const.add (continuous_const.mul hX)) hF fun σ => by
        linarith [Real.add_one_le_exp (z * X σ)]
    rwa [LayerBridge.Capacity.mean_add H (F := fun _ => 1) (G := fun σ => z * X σ) continuous_const
      (continuous_const.mul hX) hH, LayerBridge.Capacity.mean_const hH,
      LayerBridge.Capacity.mean_const_mul] at h2
  have hu : mean H (fun σ => Real.exp (z * X σ)) ≤ 1 + z * m + z ^ 2 * D := by
    have h2 := LayerBridge.Capacity.mean_mono hH hF (G := fun σ => (1 + z * X σ) +
      z ^ 2 * (X σ ^ 2 * Real.exp (e ^ 2 * |X σ|))) ((continuous_const.add
        (continuous_const.mul hX)).add (continuous_const.mul hY)) fun σ => by
          refine (exp_second (z * X σ)).trans ?_
          have h3 : |z * X σ| ≤ e ^ 2 * |X σ| := by
            rw [abs_mul, abs_of_nonneg hz0]
            exact mul_le_mul_of_nonneg_right hz4 (abs_nonneg _)
          have h4 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (sq_nonneg (z * X σ))
          have h5 : (z * X σ) ^ 2 * Real.exp (e ^ 2 * |X σ|) =
              z ^ 2 * (X σ ^ 2 * Real.exp (e ^ 2 * |X σ|)) := by ring
          linarith
    rwa [LayerBridge.Capacity.mean_add H (F := fun σ => 1 + z * X σ)
      (G := fun σ => z ^ 2 * (X σ ^ 2 * Real.exp (e ^ 2 * |X σ|)))
        (continuous_const.add (continuous_const.mul hX)) (continuous_const.mul hY) hH,
      LayerBridge.Capacity.mean_add H (F := fun _ => 1) (G := fun σ => z * X σ) continuous_const
        (continuous_const.mul hX) hH, LayerBridge.Capacity.mean_const hH,
      LayerBridge.Capacity.mean_const_mul, LayerBridge.Capacity.mean_const_mul] at h2
  have h6 := abs_le.mp hzm
  have h7 : 0 ≤ q ^ 2 * ((1 + e) ^ 2 * D) := by positivity
  change _ ≤ partition (fun σ => H σ + z * X σ) ∧ partition (fun σ => H σ + z * X σ) ≤ _
  rw [hp]
  constructor
  · calc
      _ = (1 + q * m - q ^ 2 * (e * |m| + (1 + e) ^ 2 * D)) * partition H := by
        simp only [C, m]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hZ.le
  · calc
      _ ≤ (1 + q * m + q ^ 2 * (e * |m| + (1 + e) ^ 2 * D)) * partition H :=
        mul_le_mul_of_nonneg_right (by linarith) hZ.le
      _ = _ := by
        simp only [C, m]
        ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
