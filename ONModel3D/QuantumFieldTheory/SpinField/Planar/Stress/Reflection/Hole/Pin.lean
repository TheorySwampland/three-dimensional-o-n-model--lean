module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Mono
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Pin
import Mathlib.Tactic.Ring

/-!
# Passing the angular profile to two hard pinning sets

For disjoint sets the cross term increases with the strength of each
field. Consequently the limiting curvature controls every finite-field
curvature as well.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

open Angle LayerBridge.Twist

theorem Profile.div {F : Circle → ℝ} {K d : ℝ} (h : Profile F K) (hd : 0 < d) :
    Profile (fun z => F z / d) K where
  positive := fun z => div_pos (h.positive z) hd
  nonneg := h.nonneg
  slope := fun z w hz => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.slope z w hz) hd.le
  pair := fun z => by
    rw [div_mul_div_comm, div_pow, ← sq]
    exact div_le_div_of_nonneg_right (h.pair z) (sq_nonneg _)
  parallel := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.parallel hd.le

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {x y : E → I} {J : E → ℝ} {S T : Finset I} {C : ℝ}

theorem turned_pin (T : Finset I) (t : ℝ) (z : Circle) (σ : I → Spin 2) :
    turned (pinField T t) z σ = t * ∑ i ∈ T, XY.re (XY.points I σ i / z) := by
  simp only [turned, pinField, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg (t * ·) ?_
  rw [← first_coord σ i, ← second_coord σ i]
  simp only [XY.re, XY.im, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem star_tilted (hd : Disjoint S T) (t : ℝ) (z : Circle) :
    (∫ w, graphWeight x y J w *
      Twist.star (S ∪ T) id t (fixAngles S 1 (fun _ => z)) w ∂XY.product I) =
      tilted x y J (pinField S t) (pinField T t) z := by
  rw [← (XY.points_preserving I).integral_comp (XY.points I).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  have hw : graphWeight x y J (XY.points I σ) =
      Real.exp (LayerBridge.Capacity.exchange x y J σ) := by
    simp only [LayerBridge.Capacity.exchange, XY.inner_eq]
    rfl
  have hs (i : I) (hi : i ∈ S) :
      XY.re (XY.points I σ i / fixAngles S 1 (fun _ => z) i) = (σ i).val 0 := by
    simpa only [fixAngles, ite_eq_left hi, Pi.one_apply, div_one] using first_coord σ i
  have ht (i : I) (hi : i ∈ T) :
      XY.re (XY.points I σ i / fixAngles S 1 (fun _ => z) i) = XY.re (XY.points I σ i / z) := by
    rw [fixAngles, ite_eq_right (Finset.disjoint_left.mp hd.symm hi)]
  rw [hw, Twist.star, Finset.sum_union hd]
  simp only [id_eq]
  rw [Finset.sum_congr rfl hs, Finset.sum_congr rfl ht, ← Real.exp_add, Stiffness.Slab.act,
    field_projection, turned_pin, mul_add, add_assoc]

omit [Fintype I] in
theorem pinField_nonneg (S : Finset I) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pinField S t :=
  fun _ => ite_nonneg ht le_rfl

theorem pin_cross_mono (hJ : 0 ≤ J) (hd : Disjoint S T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cross x y J (pinField S s) (pinField T s) ≤ cross x y J (pinField S t) (pinField T t) := by
  have hu (A : Finset I) : pinField A s ≤ pinField A t := by
    intro i
    unfold pinField
    split
    · exact hst
    · exact le_rfl
  refine cross_mono _ _ hJ le_rfl (pinField_nonneg _ hs) (pinField_nonneg _ hs) (hu S) (hu T) ?_
  intro i
  by_cases hi : i ∈ S
  · simp [pinField, Finset.disjoint_left.mp hd hi]
  · simp [pinField, hi]

theorem pin_cross_limit (hJ : 0 ≤ J) (hd : Disjoint S T)
    (hC : ∀ t : ℝ, 0 < t → cross x y J (pinField S t) (pinField T t) ≤ C) :
    ∃ K : ℝ, K ≤ C ∧
      Tendsto (fun t : ℝ => cross x y J (pinField S t) (pinField T t)) atTop (𝓝 K) ∧
      ∀ t : ℝ, 0 < t → cross x y J (pinField S t) (pinField T t) ≤ K := by
  let f := fun t => cross x y J (pinField S t) (pinField T t)
  let g := fun t => f (max t 1)
  have hm : Monotone g := fun _ _ h =>
    pin_cross_mono hJ hd (zero_le_one.trans (le_max_right _ _)) (max_le_max h le_rfl)
  have hb (t : ℝ) : g t ≤ C := hC _ (zero_lt_one.trans_le (le_max_right _ _))
  have hb' : BddAbove (Set.range g) := ⟨C, Set.forall_mem_range.mpr hb⟩
  refine ⟨⨆ t, g t, ciSup_le hb, (tendsto_atTop_ciSup hm hb').congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact congrArg f (max_eq_left ht)
  · intro t ht
    exact (pin_cross_mono hJ hd ht.le (le_max_left t 1)).trans (le_ciSup hb' t)

theorem pin_profile (hJ : 0 ≤ J) (hd : Disjoint S T)
    (hC : ∀ t : ℝ, 0 < t → cross x y J (pinField S t) (pinField T t) ≤ C) :
    ∃ K : ℝ, K ≤ C ∧
      Profile (fun z => Twist.joint S T (graphWeight x y J) 1 (fun _ => z)) K ∧
      ∀ t : ℝ, 0 < t → cross x y J (pinField S t) (pinField T t) ≤ K := by
  obtain ⟨K, hk, hl, hu⟩ := pin_cross_limit hJ hd hC
  refine ⟨K, hk, Profile.limit
    (G := fun t z => tilted x y J (pinField S t) (pinField T t) z / scale (S ∪ T) t)
    (fun _ => pinned_pos _ (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _)
    ?_ ?_ hl, hu⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (tilted_profile hJ (pinField_nonneg _ ht) (pinField_nonneg _ ht)).div (scale_pos _ _)
  · intro z
    have h := tendsto_star (S ∪ T) id (fixAngles S 1 (fun _ => z)) (continuous_graphWeight x y J)
    simp only [star_tilted hd] at h
    exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
