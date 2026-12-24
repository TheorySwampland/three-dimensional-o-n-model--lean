module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Statement
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Smooth partitions of unity on a cube with a small support, each function with a
smooth density of mass one near it.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped ContDiff Manifold

/-- A continuous function is close to its finite rank approximation. -/
theorem Partition.approximate {κ δ : ℝ} {M n : ℕ} {h ψ : Fin n → RealTest}
    (hP : Partition κ M h ψ) {G : (Fin 3 → ℝ) → ℝ} (hG : Continuous G)
    (hδ : ∀ x y : Fin 3 → ℝ, (∀ i, |x i| ≤ M) → (∀ i, |x i - y i| ≤ κ) → |G x - G y| ≤ δ)
    {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ M) :
    |G x - ∑ j, h j x * ∫ y, ψ j y * G y| ≤ δ := by
  have hc (j : Fin n) : HasCompactSupport (ψ j) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := fun _ : Fin 3 => -((M + 1 : ℕ) : ℝ))
      (b := fun _ => ((M + 1 : ℕ) : ℝ))) fun y hy => hP.within_density j y ?_
    by_contra hn
    push Not at hn
    exact hy ⟨fun i => (abs_le.mp (hn i)).1, fun i => (abs_le.mp (hn i)).2⟩
  have hi (j : Fin n) : Integrable fun y => ψ j y * G y :=
    ((ψ j).continuous.mul hG).integrable_of_hasCompactSupport (hc j).mul_right
  have e1 (j : Fin n) : G x - ∫ y, ψ j y * G y = ∫ y, ψ j y * (G x - G y) := by
    simp only [mul_sub]
    rw [integral_sub ((ψ j).integrable.mul_const _) (hi j), integral_mul_const, hP.mass j, one_mul]
  have e2 : G x - ∑ j, h j x * ∫ y, ψ j y * G y = ∑ j, h j x * (G x - ∫ y, ψ j y * G y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.sum_one x hx, one_mul]
  rw [e2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun j => h j x * δ) fun j _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, hP.sum_one x hx, one_mul])
  rw [abs_mul, abs_of_nonneg (hP.nonneg j x)]
  by_cases h0 : h j x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_left ?_ (hP.nonneg j x)
  rw [e1]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun y => abs_nonneg _)
    ((ψ j).integrable.mul_const δ) (.of_forall fun y => ?_)).trans_eq
      (by rw [integral_mul_const, hP.mass j, one_mul])
  change |ψ j y * (G x - G y)| ≤ ψ j y * δ
  rw [abs_mul, abs_of_nonneg (hP.nonneg_density j y)]
  by_cases h1 : ψ j y = 0
  · simp [h1]
  · exact mul_le_mul_of_nonneg_left (hδ x y hx (hP.near j x y h0 h1)) (hP.nonneg_density j y)

theorem exists_partition {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (M : ℕ) :
    ∃ (n : ℕ) (h ψ : Fin n → RealTest), Partition κ M h ψ := by
  let X : Set (Fin 3 → ℝ) := Icc (fun _ => -(M:ℝ)) fun _ => M
  have hX (x : Fin 3 → ℝ) : x ∈ X ↔ ∀ i, |x i| ≤ M := by
    simp only [X, mem_Icc, Pi.le_def, abs_le, forall_and]
  have hr : 0 < κ / 2 := half_pos hκ
  obtain ⟨t, htX, htf, hcov⟩ := (isCompact_Icc : IsCompact X).finite_cover_balls hr
  let ι := ↥htf.toFinset
  let U (c : ι) : Set (Fin 3 → ℝ) := ball c.val (κ / 2)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin 3 → ℝ)
    (isClosed_Icc : IsClosed X) U (fun _ => isOpen_ball) fun x hx => by
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨⟨c, htf.mem_toFinset.mpr hc⟩, hxc⟩
  have hfc (c : ι) : HasCompactSupport (f c) :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) (isBounded_ball.subset (hf c))
  have hfs (c : ι) : ContDiff ℝ ∞ (f c) := (f c).contMDiff.contDiff
  let b (c : ι) : ContDiffBump c.val := ⟨κ / 4, κ / 2, by positivity, by linarith⟩
  let e := (Fintype.equivFin ι).symm
  let h (j : Fin (Fintype.card ι)) : RealTest := (hfc (e j)).toSchwartzMap (hfs (e j))
  let ψ (j : Fin (Fintype.card ι)) : RealTest :=
    ((b (e j)).hasCompactSupport_normed (μ := volume)).toSchwartzMap
      ((b (e j)).contDiff_normed (n := ⊤))
  have hh (j : Fin (Fintype.card ι)) (x : Fin 3 → ℝ) : h j x = f (e j) x := rfl
  have hψ (j : Fin (Fintype.card ι)) (x : Fin 3 → ℝ) : ψ j x = (b (e j)).normed volume x := rfl
  have near1 (j : Fin (Fintype.card ι)) (x : Fin 3 → ℝ) (hx : h j x ≠ 0) :
      dist x (e j).val < κ / 2 := hf (e j) (subset_tsupport _ hx)
  have near2 (j : Fin (Fintype.card ι)) (x : Fin 3 → ℝ) (hx : ψ j x ≠ 0) :
      dist x (e j).val < κ / 2 := by
    have : x ∈ Function.support ((b (e j)).normed volume) := hx
    rwa [(b (e j)).support_normed_eq] at this
  have hin (j : Fin (Fintype.card ι)) (x : Fin 3 → ℝ) (hx : dist x (e j).val < κ / 2)
      (i : Fin 3) : |x i| ≤ ((M + 1 : ℕ) : ℝ) := by
    have h1 := (hX _).mp (htX (htf.mem_toFinset.mp (e j).property)) i
    have h2 := (dist_le_pi_dist x (e j).val i).trans hx.le
    rw [Real.dist_eq] at h2
    have h3 := abs_add_le (x i - (e j).val i) ((e j).val i)
    rw [sub_add_cancel] at h3
    push_cast
    linarith
  refine ⟨_, h, ψ, fun j x => f.nonneg _ _, fun x hx => ?_, fun j x hx => ?_,
    fun j x => (b (e j)).nonneg_normed x, fun j x => ?_, fun j => (b (e j)).integral_normed,
    fun j x hx => ?_, fun j x y h1 h2 i => ?_⟩
  · have h1 := f.sum_eq_one ((hX x).mpr hx)
    rw [finsum_eq_sum_of_fintype] at h1
    rw [← h1]
    exact Fintype.sum_equiv e _ _ fun j => rfl
  · obtain ⟨i, hi⟩ := hx
    by_contra hn
    exact absurd (hin j x (near1 j x hn) i) (not_le.mpr hi)
  · rw [hψ]
    refine ((b (e j)).normed_le_div_measure_closedBall_rIn volume x).trans_eq ?_
    rw [measureReal_def, Real.volume_pi_closedBall _ (b (e j)).rIn_pos.le,
      ENNReal.toReal_ofReal (by positivity), Fintype.card_fin]
    change 1 / (2 * (κ / 4)) ^ 3 = _
    field_simp
    norm_num
  · obtain ⟨i, hi⟩ := hx
    by_contra hn
    exact absurd (hin j x (near2 j x hn) i) (not_le.mpr hi)
  · have h3 := dist_triangle_right x y (e j).val
    have h4 := dist_le_pi_dist x y i
    rw [Real.dist_eq] at h4
    linarith [near1 j x h1, near2 j y h2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
