module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Shell

/-! # Discrete inverse-distance sums on translated windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical (contactWeight contactWeight_box contactWeight_nonneg mem_box_norm)
open OrderedPhase.Longitudinal (contactWeight_sq_box)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {V : Finset Site} {R : ℝ} {p : Site → ℝ}

/-- Only the diameter matters. The center may move with the mesh. -/
structure Window (V : Finset Site) (R : ℝ) : Prop where
  large : 1 ≤ R
  diameter : ∀ i ∈ V, ∀ j ∈ V, ‖i-j‖ ≤ 2 * R

theorem Window.row (h : Window V R) {i : Site} (hi : i ∈ V)
    (f : Site → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∑ j ∈ V, f (i-j)) ≤ ∑ z ∈ box ⌈2 * R⌉₊, f z := by
  have he : Set.InjOn (fun j => i-j) (V : Set Site) :=
    fun _ _ _ _ hij => sub_right_injective hij
  rw [← Finset.sum_image (f := f) he]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hf z)
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  exact mem_box_norm.mpr ((h.diameter i hi j hj).trans (Nat.le_ceil _))

theorem Window.ceil (h : Window V R) : (⌈2 * R⌉₊ : ℝ) ≤ 3 * R := by
  have hR := h.large
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * R)]

theorem Window.card (h : Window V R) : (V.card : ℝ) ≤ (7 * R)^3 := by
  have hR := h.large
  rcases V.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simpa using (pow_nonneg (by linarith : 0 ≤ 7 * R) 3)
  have hc := h.row hi (fun _ => 1) (fun _ => zero_le_one)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, box_card] at hc
  push_cast at hc
  exact hc.trans (pow_le_pow_left₀ (by positivity) (by linarith [h.ceil]) _)

theorem Window.cost (h : Window V R) :
    (∑ i ∈ V, ∑ j ∈ V, (1 + ‖i-j‖)⁻¹) ≤ 26 * (7 * R)^5 := by
  have hR := h.large
  have hb (i : Site) (hi : i ∈ V) : (∑ j ∈ V, (1 + ‖i-j‖)⁻¹) ≤ 26 * (7 * R)^2 := by
    refine (h.row hi contactWeight contactWeight_nonneg).trans ((contactWeight_box _).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [h.ceil]) _) (by norm_num)
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h.card (by positivity)).trans_eq ?_
  ring

theorem Window.cost_sq (h : Window V R) :
    (∑ i ∈ V, ∑ j ∈ V, ((1 + ‖i-j‖)⁻¹)^2) ≤ 26 * (7 * R)^4 := by
  have hR := h.large
  have hb (i : Site) (hi : i ∈ V) : (∑ j ∈ V, ((1 + ‖i-j‖)⁻¹)^2) ≤ 26 * (7 * R) := by
    refine (h.row hi (fun z => (contactWeight z)^2) (fun _ => sq_nonneg _)).trans
      ((contactWeight_sq_box _).trans ?_)
    linarith [h.ceil]
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h.card (by linarith)).trans_eq ?_
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
