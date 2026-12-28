module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor

/-!
# Source estimates for the assigned magnetic field and scheduled stress

The magnetic prediction at unit distance is rescaled by the ratio
of magnetic field units. The scheduled stress uses the same width for
all polarizations. Both exponents hold at every fixed positive radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ}

namespace PointSource

/-- The assigned spin observable at the origin. -/
def spin (z : Spacing → Spacing) (n : ℕ → ℕ) (i : Fin 2) : PointSource n where
  X j σ := (z (mesh (n j))).val * (σ 0).val i
  r _ := 0
  bounded _ := (coordinate_bounded 0 i).smul _
  support _ := fun _ _ he => by simp only [he 0 (mem_box_norm.mpr (by simp))]
  shrinks _ := .of_forall fun _ => by simp

theorem spin_power (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ → ℕ}, Tendsto n atTop atTop →
      ∀ i : Fin 2, ∀ R : ℝ, (spin z n i).Power Δ C R := by
  have hu : Tendsto (fun j : ℕ => (mesh j).val * (j : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [mesh_val hj, inv_mul_cancel₀ (Nat.cast_pos.mpr hj).ne']
  obtain ⟨A, hA, hb⟩ := spin_of_twist hν hS h ht mesh id 1 mesh_vanishing one_pos hu
  refine ⟨2 * A, by positivity, ?_⟩
  intro n hn i R u hu _
  let q (j : ℕ) := ⌊u * n j⌋₊
  have hq : Tendsto q atTop atTop := fraction_grows hn hu
  have hr : Tendsto (fun j => (mesh (n j)).val / (mesh (q j)).val) atTop (𝓝 u) := by
    refine (fraction_limit hn hu).congr' ?_
    filter_upwards [hq.eventually_gt_atTop 0] with j hj
    rw [mesh_val hj, div_inv_eq_mul]
  have hs := tendsto_magnetic_between_meshes hν hS h (mesh_vanishing.comp hq) hu hr
  have hp : 0 < u ^ (-Δ) := Real.rpow_pos_of_pos hu _
  filter_upwards [hs.eventually_le_const (lt_add_of_pos_right _ hp), hq.eventually hb]
    with j hj hk
  let X : Observable := fun σ => (σ 0).val i
  have hk' : prediction ((z (mesh (q j))).val • X) (q j) ≤ A := hk i
  change prediction ((z (mesh (n j))).val • X) (q j) ≤ _
  rw [prediction_smul, abs_of_pos (z _).property] at hk' ⊢
  have he := mul_le_mul hj hk' (mul_nonneg (z _).property.le (prediction_nonneg _ _))
    (add_pos hp hp).le
  rw [← mul_assoc, div_mul_cancel₀ _ (z _).property.ne'] at he
  exact he.trans_eq (by ring)

variable {B C : ℝ} {R : ℕ → ℕ+}

open Shell.Visitor

/-- A physical stress template with the prescribed schedule. -/
def stress (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (A : Tensor) : PointSource n where
  X j := physical Δ B z (mesh (n j)) (R j) A
  r j := (R j).val
  bounded _ := IsBoundedObservable.of_continuous (physical_continuous ..)
  support _ := physical_local ..
  shrinks K := by
    have hl := hs.small.const_mul (K : ℝ)
    rw [mul_zero] at hl
    filter_upwards [hl.eventually_le_const zero_lt_one, hn.eventually_gt_atTop 0] with j hj hj'
    simp only [Function.comp_apply, mesh_val hj'] at hj
    rw [mul_left_comm, inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hj'), one_mul] at hj
    exact_mod_cast hj

theorem stress_power (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    {A : Tensor} (hA : UnitTest A) (r : ℝ) :
    (stress hn hs A).Power 3 (2 * C) r := by
  intro u hu _
  have hε : 0 < C / u ^ 3 := div_pos hs.positive (pow_pos hu 3)
  filter_upwards [hs.moving hu (fraction_limit hn hu) hε] with j hj
  refine (hj A hA).trans_eq ?_
  rw [Real.rpow_neg hu.le, Real.rpow_ofNat]
  ring

end PointSource

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
