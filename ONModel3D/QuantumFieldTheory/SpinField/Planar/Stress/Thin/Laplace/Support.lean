module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Weak

/-! # Sampled support and the size of a test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 1}
  {C ε M : ℝ} {x : Point 2} {f g : RealTest}

variable {s q : ℕ}

def active (q : ℕ) (f : RealTest) : Finset Site :=
  (box (q^2)).filter fun i => f (Law.point q i) ≠ 0

theorem reading_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ) (f : RealTest)
    (σ : SpinConfiguration 2) :
    Law.reading ν s q f σ = read (H ν s) (active q f) (Law.weight q f) σ := by
  unfold Law.reading read
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro i hi hn
  have he : f (Law.point q i) = 0 := by simpa [active, hi] using hn
  simp [Law.weight, he]

theorem point_distance (hq : 0 < q) (i j : Site) :
    ‖i-j‖ = ‖Law.point q i - Law.point q j‖ * q := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have he (k : Fin 3) :
      ‖(Law.point q i - Law.point q j) k‖ = ‖(i-j) k‖ / (q:ℝ) := by
    simp only [Pi.sub_apply, Law.point, ← sub_div, Real.norm_eq_abs, abs_div,
      abs_of_pos hq', Int.norm_eq_abs, Int.cast_sub]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [← div_le_iff₀ hq', ← he]
    exact norm_le_pi_norm _ _
  · rw [← le_div_iff₀ hq']
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [he]
    exact div_le_div_of_nonneg_right (norm_le_pi_norm _ _) hq'.le

/-- A sup-norm and support bound. No regularity near the support boundary
enters the estimates. -/
structure TestBound (f : RealTest) (x : Point 2) (ε M : ℝ) : Prop where
  pos : 0 < ε
  nonneg : 0 ≤ M
  norm : ∀ y, |f y| ≤ M
  outside : ∀ y, ε < ‖y-x‖ → f y = 0

theorem testBound_of_compact (hf : HasCompactSupport ⇑f) :
    ∃ ε M : ℝ, TestBound f 0 ε M := by
  change IsCompact (tsupport f) at hf
  obtain ⟨ε, hε, hε'⟩ := hf.isBounded.exists_pos_norm_le
  obtain ⟨M, hM, hM'⟩ := (hf.image f.continuous).isBounded.exists_pos_norm_le
  refine ⟨ε, M, hε, hM.le, fun y => ?_, fun y hy => ?_⟩
  · by_cases h : f y = 0
    · simpa [h] using hM.le
    simpa only [Real.norm_eq_abs] using
      hM' (f y) (Set.mem_image_of_mem f (subset_tsupport f h))
  · rw [sub_zero] at hy
    exact image_eq_zero_of_notMem_tsupport (fun h => hy.not_ge (hε' y h))

theorem TestBound.window (hf : TestBound f x ε M) (hq : 0 < q) (hε : 1 ≤ ε * q) :
    Window (active q f) (ε * q) := by
  have hu (i : Site) (hi : i ∈ active q f) : ‖Law.point q i - x‖ ≤ ε :=
    le_of_not_gt fun h => (Finset.mem_filter.mp hi).2 (hf.outside _ h)
  refine ⟨hε, fun i hi j hj => ?_⟩
  rw [point_distance hq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
    (add_le_add (hu _ hi) ((norm_sub_rev _ _).le.trans (hu _ hj)))

theorem TestBound.weights (hf : TestBound f x ε M) (hq : 0 < q) (hε : 1 ≤ ε * q)
    (hpos : ∀ y, 0 ≤ f y) : Weights (Law.weight q f) (active q f) q ε M :=
  ⟨hq, hf.window hq hε,
    fun _ _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hpos _), fun _ _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf.norm _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩

theorem TestBound.large (hf : TestBound f x ε M)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) :
    ∀ᶠ n in atTop, 0 < q n ∧ 1 ≤ ε * q n := by
  have hq' : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  filter_upwards [hq.eventually (eventually_gt_atTop 0),
    hq'.eventually (eventually_ge_atTop (1/ε))] with n hn hn'
  exact ⟨hn, (div_le_iff₀' hf.pos).mp hn'⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
