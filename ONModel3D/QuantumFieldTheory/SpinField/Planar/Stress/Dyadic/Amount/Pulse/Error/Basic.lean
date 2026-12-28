module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Definition

/-! Each white coordinate contributes its own squared amplitude to the
innovation estimate. The full bill includes both halves of the panel,
so it bounds the change in the first family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Error

open MeasureTheory ProbabilityTheory Filter
open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Height.Distance
open scoped ProbabilityTheory

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

section

variable {K J : Type} [Fintype K] [Fintype J]

theorem gain_scale (μ : Grid.Law) (S : Finset Site)
    (G : J → Observable) (X : Observable) (a : ℝ) :
    gain μ (read S) G (fun σ => a * X σ) = a^2 * gain μ (read S) G X := by
  simp only [gain, Pulse.price, shiftMean, Precision.mean, integral_const_mul,
    ← mul_sub, mul_pow]

theorem change_scale (μ : Grid.Law) (G : J × Fin 2 → Observable)
    (X : Observable) (m : J → Bool) (a : ℝ) :
    Cost.change μ G (fun σ => a * X σ) m = a^2 * Cost.change μ G X m := by
  simp only [Cost.change, Precision.mean, integral_const_mul, ← mul_sub, mul_pow]

theorem change_nonneg (μ : Grid.Law) (G : J × Fin 2 → Observable)
    (X : Observable) (m : J → Bool) : 0 ≤ Cost.change μ G X m :=
  integral_nonneg fun _ => sq_nonneg _

theorem left_change (μ : Grid.Law) (S : Finset Site)
    (x : K ⊕ J → Site) (b : K ⊕ J → ℝ) (m : K ⊕ J → K ⊕ J → Bool) :
    (∑ p : K × Fin 2, ∫ e,
      Cost.change (Far.prior μ S e) (pointReading x b)
        (pointReading x b (.inl p.1,p.2)) (m (.inl p.1)) ∂μ.toMeasure.map (read S)) ≤
      Cost.bill μ S x b m := by
  rw [Fintype.sum_prod_type, Cost.bill, Fintype.sum_sum_type]
  refine le_add_of_le_of_nonneg (le_of_eq ?_) ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∫ e, Cost.change (Far.prior μ S e) (pointReading x b)
      (fun σ => b (.inl k) * coord i (x (.inl k)) σ) (m (.inl k)) ∂μ.toMeasure.map (read S)) = _
    simp_rw [change_scale,integral_const_mul]
    rfl
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => change_nonneg ..)

theorem first_rows {w : ℝ}
    (h : (Fintype.card (K ⊕ J) : ℝ) ≤ 16000 * w^3) :
    (Fintype.card (K × Fin 2) : ℝ) ≤ 32000 * w^3 := by
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  rw [Fintype.card_sum,Nat.cast_add] at h
  linarith only [h,Nat.cast_nonneg (α := ℝ) (Fintype.card J)]

end

def price (C u : ℝ) : ℝ := 32000 * C * (4 * (8/u) + 24)

theorem price_pos {C u : ℝ} (hC : 0 < C) (hu : 0 < u) : 0 < price C u := by
  unfold price
  positivity

/-- Charge the variation and the cellwise constant part at the same
mesh order. No lower bound on the number of retained rows is needed. -/
theorem aggregate {P : Type} [Fintype P] {C u M B k T W : ℝ}
    (hC : 0 < C) (hu : 0 < u) (hM : 0 < M) (hB : 0 < B) (hk : 0 < k) (hT : 0 ≤ T)
    (hn : (Fintype.card P : ℝ) ≤ 32000 * W^3)
    {X Y : P → ℝ}
    (h : ∀ p, X p ≤ M/B * (C * T * ((8/u) * (1/k))) ∧
      Y p ≤ M/B * (C * T)) :
    4 * (∑ p, X p) + 24 / k * (∑ p, Y p) ≤
      price C u * W^3 * M / B * T * (1/k) := by
  have hsum {Z : P → ℝ} {z : ℝ} (hz : 0 ≤ z) (hZ : ∀ p, Z p ≤ z) :
      (∑ p, Z p) ≤ 32000 * W^3 * z := by
    have ha := Finset.sum_le_sum (s := Finset.univ) fun p _ => hZ p
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right hn hz)
  have ha := hsum (hZ := fun p => (h p).1) (by positivity)
  have hb := hsum (hZ := fun p => (h p).2) (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 24/k))).trans_eq ?_
  unfold price
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Error
end
