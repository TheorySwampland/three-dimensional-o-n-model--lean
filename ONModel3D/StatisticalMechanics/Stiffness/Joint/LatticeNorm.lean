module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Basic
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Bound
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Moment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Exponential

/-! The mean square of the joint field at every scale at least one is bounded by a
continuous seminorm of the test, uniformly in the scale. This allows tests which
move with the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

theorem pow_mul_abs_le_sampleNorm (f : RealTest) (y : Point 2) :
    ‖y‖^4 * |f y| ≤ sampleNorm f := by
  rw [← norm_unit]
  change _ ≤ sampleSeminorm 1 (directionTest unit f)
  rw [sampleSeminorm, add_apply]
  exact (SchwartzMap.norm_pow_mul_le_seminorm ℝ (directionTest unit f) 4 y).trans
    (le_add_of_nonneg_left (apply_nonneg _ _))

/-- A bound of a scalar test with decay bounds its seminorm. -/
theorem sampleNorm_le {f : RealTest} {M L : ℝ} (hM : ∀ y, |f y| ≤ M)
    (hL : ∀ y, ‖y‖^4 * |f y| ≤ L) : sampleNorm f ≤ M + L := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hl : 0 ≤ L := (by positivity : (0:ℝ) ≤ ‖(0 : Point 2)‖^4 * |f 0|).trans (hL 0)
  change sampleSeminorm 1 (directionTest unit f) ≤ _
  rw [sampleSeminorm, add_apply]
  refine add_le_add (SchwartzMap.seminorm_le_bound ℝ 0 0 _ hm fun y => ?_)
    (SchwartzMap.seminorm_le_bound ℝ 4 0 _ hl fun y => ?_)
  · rw [norm_iteratedFDeriv_zero, pow_zero, one_mul, norm_unit]
    exact hM y
  · rw [norm_iteratedFDeriv_zero, norm_unit]
    exact hL y

/-- Translations by at most one unit change the seminorm by a bounded factor. -/
theorem sampleNorm_shift_le {z : Point 2} (hz : ‖z‖ ≤ 1) (f : RealTest) :
    sampleNorm (shiftProbe z f) ≤ 17 * sampleNorm f := by
  have h0 (y : Point 2) := abs_le_sampleNorm f (y - z)
  have h4 (y : Point 2) := pow_mul_abs_le_sampleNorm f (y - z)
  refine (sampleNorm_le (M := sampleNorm f) (L := 16 * sampleNorm f) (fun y => ?_)
    fun y => ?_).trans_eq (by ring)
  · exact h0 y
  · rw [shiftProbe_apply]
    have h1 : ‖y‖ ≤ ‖y - z‖ + 1 := by
      linarith only [norm_le_norm_sub_add y z, hz]
    have h2 : ‖y‖^4 ≤ 8 * (‖y - z‖^4 + 1) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans ?_
      refine (add_pow_le (norm_nonneg _) zero_le_one 4).trans_eq ?_
      norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (f (y - z)))
    linarith only [h3, h0 y, h4 y]

theorem norm_half_le {r : Scale} (hr : 1 ≤ r.val) (i : Fin 3) : ‖half r i‖ ≤ 1 := by
  have hp := r.property
  have hr' : (0:ℝ) < r.val := hp
  rw [half, norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith only [hr])

theorem sampleNorm_bondTest_le {r : Scale} (hr : 1 ≤ r.val) (i : Fin 3) (f : RealTest) :
    sampleNorm (bondTest r i f) ≤ 17 * sampleNorm f :=
  sampleNorm_shift_le (by rw [norm_neg]; exact norm_half_le hr i) f

theorem sum_sq_bond_le {r : Scale} (hr : 1 ≤ r.val) (i : Fin 3) (f : RealTest) (S : Finset Site) :
    ∑ x ∈ S, f (bondPoint r i x) ^ 2 ≤ 17 * sampleConstant * r.val^3 * sampleNorm f ^ 2 := by
  have hr' : (0:ℝ) < r.val := r.property
  have h1 : ∑ x ∈ S, f (bondPoint r i x) ^ 2 ≤
      ∑ x ∈ S, sampleNorm f * |bondTest r i f (samplePoint r x)| := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [bondTest_sample, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (abs_le_sampleNorm f _) (abs_nonneg _)
  rw [← Finset.mul_sum] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left (sum_abs_sample_le hr _ S) (apply_nonneg _ _)).trans ?_)
  have h2 := mul_le_mul_of_nonneg_left (sampleNorm_bondTest_le hr i f)
    (mul_nonneg (apply_nonneg sampleNorm f)
      (mul_nonneg sampleConstant_pos.le (pow_nonneg hr'.le 3)))
  linarith only [h2]

theorem exists_bonds {u : Fin 3 → RealTest} (hu : Compact u) (r : Scale) :
    ∃ P : Finset (Site × Fin 3), ∀ x i, u i (bondPoint r i x) ≠ 0 → (x,i) ∈ P := by
  classical
  refine ⟨Finset.univ.biUnion fun i => (finite_bond (hu i) r i).toFinset ×ˢ {i}, fun x i h => ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_product.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr h, Finset.mem_singleton_self i⟩⟩

theorem rpow_scale_sq (r : Scale) : (r.val ^ (-(3:ℝ)/2)) ^ 2 * r.val ^ 3 = 1 := by
  have hr : (0:ℝ) < r.val := r.property
  rw [← Real.rpow_natCast (r.val ^ (-(3:ℝ)/2)) 2, ← Real.rpow_mul hr.le,
    ← Real.rpow_natCast r.val 3, ← Real.rpow_add hr]
  norm_num

theorem current_sq_le (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) {r : Scale}
    (hr : 1 ≤ r.val) {u : Fin 3 → RealTest} (hu : Compact u) :
    (∫ σ, currentField β T r u σ ^ 2 ∂ν.toMeasure) ≤
      β * ‖T‖^2 * (17 * sampleConstant) * ∑ i, sampleNorm (u i) ^ 2 := by
  classical
  obtain ⟨P,hP⟩ := exists_bonds hu r
  simp only [currentField_eq_sum hP]
  refine (Twist.integral_currents_sq_le hβ hν hT P _).trans ?_
  rw [mul_assoc (β * ‖T‖^2) (17 * sampleConstant)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∑ x ∈ P, (r.val ^ (-(3:ℝ)/2) * u x.2 (bondPoint r x.2 x.1)) ^ 2 ≤
      ∑ i, ∑ x ∈ P.image Prod.fst, (r.val ^ (-(3:ℝ)/2)) ^ 2 * u i (bondPoint r i x) ^ 2 := by
    let g (p : Site × Fin 3) : ℝ :=
      (r.val ^ (-(3:ℝ)/2)) ^ 2 * u p.2 (bondPoint r p.2 p.1) ^ 2
    have hg (p : Site × Fin 3) : 0 ≤ g p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hs : P ⊆ P.image Prod.fst ×ˢ Finset.univ := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    calc _ = ∑ x ∈ P, g x := Finset.sum_congr rfl fun x _ => mul_pow _ _ 2
      _ ≤ ∑ x ∈ P.image Prod.fst ×ˢ Finset.univ, g x :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ => hg x
      _ = _ := Finset.sum_product_right _ _ _
  refine h1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_sq_bond_le hr i (u i) _) (sq_nonneg _)).trans_eq ?_
  linear_combination (17 * sampleConstant * sampleNorm (u i) ^ 2) * rpow_scale_sq r

theorem sampleSeminorm_direction_le (y : SpinSpace N) (f : RealTest) :
    sampleSeminorm N (directionTest y f) ≤ 2 * ‖y‖ * sampleNorm f := by
  have h0 := apply_nonneg sampleNorm f
  rw [sampleSeminorm, add_apply, mul_assoc, two_mul]
  refine add_le_add (SchwartzMap.seminorm_le_bound ℝ 0 0 _ (by positivity) fun z => ?_)
    (SchwartzMap.seminorm_le_bound ℝ 4 0 _ (by positivity) fun z => ?_)
  · rw [norm_iteratedFDeriv_zero, pow_zero, one_mul, directionTest_apply, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_le_sampleNorm f z) (norm_nonneg _)
  · rw [norm_iteratedFDeriv_zero, directionTest_apply, norm_smul, ← mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_mul_abs_le_sampleNorm f z) (norm_nonneg _)

/-- One constant bounds the mean square of the joint field for all compact tests. -/
theorem exists_joint_sq_bound (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (y : SpinSpace N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Scale, 1 ≤ r.val → ∀ w : Test, Compact w →
      (∫ σ, jointField β T (magnetization ν) y r w σ ^ 2 ∂ν.toMeasure) ≤
        C * ∑ a, sampleNorm (w a) ^ 2 := by
  obtain ⟨D,hD,H⟩ := exists_fluctuation_even_bound hβ
  let A := β * ‖T‖^2 * (17 * sampleConstant)
  let B := ((2*1).factorial : ℝ) * Real.exp (1/2) * D^1 * (2 * ‖y‖)^2
  have hA : 0 ≤ A := by have := sampleConstant_pos; positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨2 * (A + B), by positivity, fun r hr w hw => ?_⟩
  have h1 := current_sq_le hβ hν hT hr (u := fun i => w (some i)) fun i => hw _
  have h2 : (∫ σ, spinField (magnetization ν) y r (w none) σ ^ 2 ∂ν.toMeasure) ≤
      B * sampleNorm (w none) ^ 2 := by
    refine (H (Amplitude.ergodic_of_phase hβ hν) rfl hr (directionTest y (w none)) 1).trans ?_
    have h3 := pow_le_pow_left₀ (apply_nonneg _ _) (sampleSeminorm_direction_le y (w none)) (2*1)
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    simp only [B]
    ring
  have hc := continuous_currentField (N := N) (β := β) (T := T) r fun i => w (some i)
  have hs := continuous_spinField (magnetization ν) y r (w none)
  have hi1 : Integrable (fun σ => currentField β T r (fun i => w (some i)) σ ^ 2) ν.toMeasure :=
    Twist.integrable (hc.pow 2)
  have hi2 : Integrable (fun σ => spinField (magnetization ν) y r (w none) σ ^ 2) ν.toMeasure :=
    Twist.integrable (hs.pow 2)
  have h3 : (∫ σ, jointField β T (magnetization ν) y r w σ ^ 2 ∂ν.toMeasure) ≤
      2 * ((∫ σ, currentField β T r (fun i => w (some i)) σ ^ 2 ∂ν.toMeasure) +
        ∫ σ, spinField (magnetization ν) y r (w none) σ ^ 2 ∂ν.toMeasure) := by
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    refine integral_mono (Twist.integrable ((continuous_jointField _ _ _ _).pow 2))
      ((hi1.add hi2).const_mul 2) fun σ => ?_
    simp only [jointField]
    nlinarith only [sq_nonneg (currentField β T r (fun i => w (some i)) σ -
      spinField (magnetization ν) y r (w none) σ)]
  rw [Fintype.sum_option]
  have h4 : 0 ≤ ∑ i, sampleNorm (w (some i)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 := mul_nonneg hB h4
  have h6 := mul_nonneg hA (sq_nonneg (sampleNorm (w none)))
  change _ ≤ A * _ at h1
  linarith only [h1, h2, h3, h5, h6]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
