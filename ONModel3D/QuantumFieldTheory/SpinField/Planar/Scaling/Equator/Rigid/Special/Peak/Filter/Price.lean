module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! The vector wall price is homogeneous, subadditive and controlled
on every larger wall with the same constant as a scalar price. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open QFTInfra.LatticeMaximalCorrelation (shift_smul)

variable {s e : ℝ} {V W : Fin 3 → Observable}

theorem m_nonneg (s : ℝ) (V : Fin 3 → Observable) : 0 ≤ m s V :=
  Finset.sum_nonneg fun _ _ => prediction_nonneg ..

theorem prediction_le_m (s : ℝ) (V : Fin 3 → Observable) (i : Fin 3) :
    prediction (V i) ⌊s⌋₊ ≤ m s V :=
  Finset.single_le_sum (f := fun j => prediction (V j) ⌊s⌋₊)
    (fun _ _ => prediction_nonneg ..) (Finset.mem_univ i)

theorem m_smul (s c : ℝ) (V : Fin 3 → Observable) : m s (c • V) = |c| * m s V := by
  simp only [m, Pi.smul_apply, prediction_smul, Finset.mul_sum]

theorem m_zero (s : ℝ) : m s 0 = 0 := by
  simpa only [zero_smul, abs_zero, zero_mul] using m_smul s 0 0

theorem m_add_le (h : ∀ i, IsBoundedObservable (V i)) (k : ∀ i, IsBoundedObservable (W i))
    (s : ℝ) : m s (V+W) ≤ m s V + m s W := by
  rw [m, m, m, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => prediction_add_le (h i) (k i) _

theorem m_sub_le (h : ∀ i, IsBoundedObservable (V i)) (k : ∀ i, IsBoundedObservable (W i))
    (s : ℝ) : m s (V-W) ≤ m s V + m s W := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ W]
  have he := m_add_le h (W := (-1:ℝ) • W) (fun i => (k i).smul _) s
  rw [m_smul, abs_neg, abs_one, one_mul] at he
  exact he

theorem Curled.smul (h : Curled s V e) (c : ℝ) : Curled s (c • V) (|c| * e) := by
  intro f hf i j
  have hc : curl s (c • V) i j = c • curl s V i j := by
    simp only [curl, Pi.smul_apply, grad_smul, smul_sub]
  have hs (X : Observable) : smear s f (c • X) = c • smear s f X := by
    rw [smear, smear, smul_comm c]
    simp only [Finset.smul_sum, shift_smul, smul_comm c]
  rw [hc, hs, prediction_smul]
  exact mul_le_mul_of_nonneg_left (h f hf i j) (abs_nonneg _)

theorem m_transfer (ν : Grid.Law) (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ V : Fin 3 → Observable, (∀ i, Reading ν s (V i)) →
      ∀ u ≥ s, m u V ≤ C * m s V := by
  obtain ⟨C,hC,h⟩ := predictionComparison ht
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually h] with s hs V hV u hu
  rw [m, m, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    hs _ (hV i).bounded (hV i).support _ (Nat.floor_mono hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
