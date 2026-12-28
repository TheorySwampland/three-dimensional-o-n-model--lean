module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Special
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test

/-!
# The unit-shell stress test of a special conformal vector field

The cutoff is one on the unit ball and zero outside the doubled ball.
The fourth power comes from the volume and the degree-one symmetric
gradient of the rescaled quadratic field.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

def cutoff (x : Point 2) : ℝ := 1 - radialCut 0 x

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := contDiff_const.sub (radialCut_smooth _)

theorem cutoff_one {x : Point 2} (hx : radius x ≤ 1) : cutoff x = 1 := by
  have hh : radius x ≤ shellSize 0 := by simpa [shellSize] using hx
  rw [cutoff,radialCut_zero_of_le hh,sub_zero]

theorem cutoff_zero {x : Point 2} (hx : 2 ≤ radius x) : cutoff x = 0 := by
  have hh : 2 * shellSize 0 ≤ radius x := by simpa [shellSize] using hx
  rw [cutoff,radialCut_one_of_le hh,sub_self]

theorem cutoff_compact : HasCompactSupport cutoff := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  exact hx (cutoff_zero (h.le.trans (Scaling.Collision.norm_le_radius _)))

def pulse (i j : Fin 3) : RealTest :=
  (cutoff_compact.mul_right (f' := fun x => WardFlux.specialField x i j)).toSchwartzMap
    (cutoff_smooth.mul ((contDiff_apply ℝ _ j).comp (WardFlux.special_smooth i)))

theorem pulse_compact (i j : Fin 3) : HasCompactSupport ⇑(pulse i j) :=
  cutoff_compact.mul_right (f' := fun x => WardFlux.specialField x i j)

theorem pulse_apply (i j : Fin 3) (x : Point 2) :
    pulse i j x = cutoff x * WardFlux.specialField x i j := rfl

def field (b : Point 2) (j : Fin 3) : RealTest := ∑ i, b i • pulse i j

theorem field_compact (b : Point 2) (j : Fin 3) : HasCompactSupport ⇑(field b j) := by
  apply HasCompactSupport.of_support_subset_isCompact cutoff_compact.isCompact
  intro x hx
  by_contra hn
  have he : cutoff x = 0 := image_eq_zero_of_notMem_tsupport hn
  apply hx
  simp [field, sum_apply, smul_apply, pulse_apply, he]

theorem field_strain (b x : Point 2) (j k : Fin 3) :
    strain (field b) x j k = ∑ i, b i * strain (pulse i) x j k := by
  simp only [strain, Matrix.of_apply, ← wardPartial_apply, field, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The actual compact vector field with special conformal parameter `b`. -/
theorem field_apply (b x : Point 2) (j : Fin 3) :
    field b j x = cutoff x * (2 * (b ⬝ᵥ x) * x j - radius x ^ 2 * b j) := by
  simp only [field, sum_apply, smul_apply, smul_eq_mul, pulse_apply, WardFlux.specialField,
    Pi.sub_apply, Pi.smul_apply]
  simp [dotProduct, Fin.sum_univ_succ, axis, Pi.single_apply]
  fin_cases j <;> norm_num <;> ring

theorem strain_entry_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (b x : Point 2) (i j : Fin 3),
      |strain (field b) x i j| ≤ D * ‖b‖ := by
  have hb (q : Fin 3 × Fin 3 × Fin 3) :
      ∃ C : ℝ, ∀ x, |strain (pulse q.1) x q.2.1 q.2.2| ≤ C := by
    have hA := strain_isWindow (pulse_compact q.1)
    have hc : HasCompactSupport (fun x => strain (pulse q.1) x q.2.1 q.2.2) :=
      hA.1.comp_left (g := fun T : Tensor => T q.2.1 q.2.2) rfl
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous (hA.continuous_entry q.2.1 q.2.2)
    exact ⟨C, fun x => by simpa only [Real.norm_eq_abs] using hC x⟩
  choose C hC using hb
  obtain ⟨E,hE⟩ := Finite.exists_le C
  refine ⟨3*(|E|+1),by positivity,?_⟩
  intro b x i j
  rw [field_strain]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 3, ‖b‖ * (|E|+1) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm b a)
        ((hC (a,i,j) x).trans ((hE _).trans ((le_abs_self E).trans
          (le_add_of_nonneg_right zero_le_one)))) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num; ring

def polarization (bs : List (Point 2)) (u : Config 2 bs.length)
    (i : Fin bs.length) : Tensor :=
  (scale i.val)^4 • strain (field (bs.get i)) (u i)

theorem polarization_symm (bs : List (Point 2)) (u : Config 2 bs.length)
    (i : Fin bs.length) : (polarization bs u i).IsSymm :=
  (strain_symm _ _).smul _

theorem polarization_continuous (bs : List (Point 2)) : Continuous (polarization bs) := by
  refine continuous_pi fun i => ?_
  have hc : Continuous (strain (field (bs.get i))) :=
    continuous_matrix (strain_isWindow (field_compact _)).continuous_entry
  exact (hc.comp (continuous_apply i)).const_smul ((scale i.val)^4)

theorem polarization_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ bs : List (Point 2), ∀ u : Config 2 bs.length,
      ∀ i : Fin bs.length, ∀ j k : Fin 3,
        |polarization bs u i j k| ≤ C * ‖bs.get i‖ := by
  obtain ⟨C,hC,hb⟩ := strain_entry_bound
  refine ⟨C,hC,?_⟩
  intro bs u i j k
  rw [polarization, Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hb _ _ _ _)
  exact pow_le_one₀ (scale_pos _).le ((scale_le _).trans (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
