module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Uniform

/-! Uniform response and orthogonal partition cost under the bounded cylinder twist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open NonGaussian.Threshold (betaChi_pos)

variable {R : ℕ} {t : ℝ} {w : Site → ℝ}

theorem W_nonneg (R : ℕ) :
    0 ≤ XY.freeCoupling betaChi (Pressure.left R) (Pressure.volume R) :=
  XY.freeCoupling_nonneg betaChi_pos.le _ _

theorem U_nonneg (o : ↥(Pressure.volume R)) (H : Site → ℝ) (ht : 0 ≤ t)
    (i : ↥(Pressure.volume R)) : 0 ≤ U (W o) H (u R t) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (u_nonneg R ht j.val)
    (Dose.K_nonneg (first o) (last o) (W_nonneg R) H _ _)

theorem bound (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (o : ↥(Pressure.volume R)) (t : ℝ), 0 < t →
      ∀ w : Site → ℝ, 0 ≤ w → (∀ x ∉ Pressure.middle R, w x = 0) →
      cross (W o) (u R t + v R t + w) (v R t + w) (u R t) ≤ C := by
  obtain ⟨C,hC,h⟩ := Angle.uniformCross_ratio ht (a := 1) zero_le_one
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 5] with R hR o t ht' w hw hs
  have he : u R t + v R t + w = v R t + w + u R t := by abel
  rw [he]
  refine cross_uniform o (Pressure.left_subset R) (disjoint (by omega : 1 ≤ R)).symm
    (Angle.uniformCross_swap (h R (by exact_mod_cast hR) 0 _ _ _ ?_ ?_))
    (add_nonneg (v_nonneg _ ht'.le) hw) (u_nonneg _ ht'.le) ?_ ?_

  · intro x hx
    rw [sub_zero, one_mul]
    exact Critical.mem_box_norm.mp (Finset.mem_inter.mp hx).1
  · exact fun _ hx _ hy => separated (by omega) hx hy
  · intro x hx
    have hn := not_or.mp (mt Finset.mem_union.mpr hx)
    simp [v, hn.1, hs x hn.2]
  · exact fun _ hx => ite_eq_right hx

theorem bound_middle (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (o : ↥(Pressure.volume R)) (t : ℝ), 0 < t →
      ∀ w : Site → ℝ, 0 ≤ w → (∀ x ∉ Pressure.middle R, w x = 0) →
      cross (W o) (u R t + v R t + w) w (u R t) ≤ C := by
  obtain ⟨C,hC,h⟩ := bound ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with R hr o t ht' w hw hs
  refine le_trans ?_ (hr o t ht' w hw hs)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (v_nonneg R ht'.le i.val)) (U_nonneg o _ ht'.le i)

theorem comparison (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (o : ↥(Pressure.volume R)) (t : ℝ), 0 < t →
      ∀ w : Site → ℝ, 0 ≤ w → (∀ x ∉ Pressure.middle R, w x = 0) →
      Dose.Z (W o) (u R t + v R t + w) ≤
        C * ∫ z, tilt (W o) (v R t + w) (u R t) z ∂XY.product ↥(Pressure.volume R) := by

  obtain ⟨C,_,h⟩ := bound ht
  refine ⟨Real.exp (2*C), Real.exp_pos _, ?_⟩
  filter_upwards [h] with R hr o t ht' w hw hs
  have hc := hr o t ht' w hw hs
  have he : u R t + v R t + w = v R t + w + u R t := by abel
  rw [he] at hc ⊢
  refine (partition_cost (first o) (last o) (W_nonneg R)
    (add_nonneg (v_nonneg R ht'.le) hw) (u_nonneg R ht'.le)).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hc zero_le_two)) ?_
  rw [Z_tilt]
  exact (Plane.Z_pos _ _ _ _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive
end
