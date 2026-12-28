module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Specification
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! A box version of `particle-vortex-duality/work/thermal/hot.md` (4).
Use the aligned boundary for the locally heated state, delete its common
exterior spin and compare the remaining free box to the homogeneous free
state. Only the aligned one-arm estimate is needed at criticality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos boxDensity boxDensity_pos boxSum_pos boxSum_scale)
open scoped InnerProductSpace

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
  {T : ℕ → ℝ} {M R : ℕ} {t β C : ℝ} {x y : Site}

/-- Only a single centered observable, with its actual aligned boundary,
is needed to control all temperatures and both endpoints. -/
def OneArm (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ R in atTop, arm betaChi (box R) 0 ^ 2 ≤ C * boxDensity ν R

private theorem inside (M : ℕ) (hx : x ∈ box R) : x ∈ box ((M+1)*R) :=
  Cut.box_subset (Nat.le_mul_of_pos_left _ (Nat.succ_pos M)) hx

theorem arm_center (M : ℕ) (hβ : β ∈ Set.Icc 0 betaChi) (hx : x ∈ box R) :
    arm β (box ((M+1)*R)) x ≤ arm betaChi (box (M*R)) 0 := by
  have hs : move x (box (M*R)) ⊆ box ((M+1)*R) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    change x + z ∈ box ((M+1)*R)
    rw [mem_box_norm,Nat.succ_mul,Nat.cast_add,add_comm ((M*R : ℕ) : ℝ)]
    exact (norm_add_le _ _).trans (add_le_add (mem_box_norm.mp hx) (mem_box_norm.mp hz))
  have hi : x ∈ move x (box (M*R)) := by
    simpa using (mem_move x 0).mpr (show (0 : Site) ∈ box (M*R) from
      mem_box_norm.mpr (by rw [norm_zero]; positivity))
  rw [← arm_translate betaChi _ x]
  exact (arm_mono hβ.1 hβ.2 (hs hi)).trans (arm_antitone betaChi_pos.le hs hi)

/-- No term depending on the inner temperature remains in the error.
This includes identical sites and every intermediate temperature. -/
theorem pair_exterior (hν : IsFreeBoundaryState betaChi ν) (M : ℕ)
    (hβ : temperature betaChi T R t ∈ Set.Icc 0 betaChi)
    (hx : x ∈ box R) (hy : y ∈ box R) :
    pair (table ν T (M+1) R t) x y ≤
      spinTwoPoint (Reheat.row T t R) (y-x) + arm betaChi (box (M*R)) 0 ^ 2 := by
  have ha := inside M hx
  have hb := inside M hy
  refine (pair_table_le_plus hν hβ.1 ha hb).trans ((pair_plus_le hβ.1 ha hb).trans ?_)
  rw [sq]
  exact add_le_add (pair_free_le hβ.1 ha hb)
    (mul_le_mul (arm_center M hβ hx) (arm_center M hβ hy)
      (arm_nonneg hβ.1 hb) ((arm_nonneg hβ.1 ha).trans (arm_center M hβ hx)))

theorem window_pair (ν μ : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) :
    (∫ σ, window ν R σ ∂μ.toMeasure) =
      (∑ x ∈ box R, ∑ y ∈ box R, pair μ x y) / ((R : ℝ)^3 * boxSum ν R) := by
  unfold window
  rw [integral_div, integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ =>
    integrable_spin_inner μ x y)]
  simp_rw [integral_finsetSum _ (fun y _ => integrable_spin_inner μ _ y)]
  rfl

/-- The loss of two powers of the susceptibility scale is exactly
offset by two of the three factors of the larger radius. -/
theorem density_enlarge (hν : IsFreeBoundaryState betaChi ν) (hM : 0 < M) (hR : 0 < R) :
    boxDensity ν (M*R) ≤ slidingConstant / M * boxDensity ν R := by
  have hs := boxSum_scale hν hR (Nat.le_mul_of_pos_left R hM)
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [boxDensity, pow_succ _ 2, ← div_div]
  exact (div_le_div_of_nonneg_right hs (by positivity)).trans_eq (by
    rw [boxDensity,Nat.cast_mul]
    ring)

theorem window_exterior (hν : IsFreeBoundaryState betaChi ν)
    (hM : 0 < M) (hR : 0 < R)
    (hβ : temperature betaChi T R t ∈ Set.Icc 0 betaChi)
    (hC : 0 < C) (ha : arm betaChi (box (M*R)) 0 ^ 2 ≤ C * boxDensity ν (M*R)) :
    (∫ σ, window ν R σ ∂(table ν T (M+1) R t).toMeasure) ≤
      (∫ σ, window ν R σ ∂(Reheat.row T t R).toMeasure) + 729 * C * slidingConstant / M := by
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hX := boxSum_pos hν R
  have hD := mul_pos (pow_pos hr 3) hX
  have hpair := Finset.sum_le_sum (s := box R) fun x hx =>
    Finset.sum_le_sum (s := box R) fun y hy => pair_exterior hν M hβ hx hy
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hpair
  rw [window_pair,window_eq (μ := Reheat.row T t R) ν (XY.freeState_stationary hβ.1)]
  refine (div_le_div_of_nonneg_right hpair hD.le).trans ?_
  rw [add_div,add_le_add_iff_left,div_le_iff₀ hD,← mul_assoc,← sq]
  have hb := ha.trans (mul_le_mul_of_nonneg_left (density_enlarge hν hM hR) hC.le)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (volume hR) 2) hb (sq_nonneg _)
    (sq_nonneg _)).trans_eq ?_
  rw [boxDensity]
  field_simp
  ring

/-- Ginibre supplies the other side directly at homogeneous temperature. -/
theorem homogeneous_le (hν : IsFreeBoundaryState betaChi ν)
    (hβ : temperature betaChi T R t ∈ Set.Icc 0 betaChi) :
    (∫ σ, window ν R σ ∂(Reheat.row T t R).toMeasure) ≤
      ∫ σ, window ν R σ ∂ν.toMeasure := by
  have hu (x : Site) : spinTwoPoint (Reheat.row T t R) x ≤ spinTwoPoint ν x := by
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact PhaseDiagram.Threshold.free_twoPoint_mono hβ.1 hβ.2 x
  rw [window_eq (μ := Reheat.row T t R) ν (XY.freeState_stationary hβ.1),
    window_eq ν (NonGaussian.Threshold.state_of_free hν).stationary]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hu _)
    (mul_nonneg (by positivity) (boxSum_pos hν R).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose
end
