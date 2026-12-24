module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Aligned
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Table
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Reflect
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Phase
public import ONModel3D.StatisticalMechanics.PhaseDiagram.LengthReduction

/-! Every skew generator has a nonnegative twist form in every homogeneous
phase. In the frame of the mean, reversing one axis removes the mixed terms
of different coordinate planes. The mean square of a finite sum of currents is
then at most its contact term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace
open FixedCenter.Large
open FixedCenter.Large.Spectrum (Table)
open Generator (axis basicRotation_apply twist_add_left twist_add_right twist_smul_left
  twist_smul_right twist_rotate conjugate_skew twist_flip_zero exists_flip flip_fix
  skew_eq_sum)

variable {N : ℕ+} {β : ℝ} {ν μ : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N}

theorem inner_basicRotation {p q : Fin N} (h : p ≠ q) (u v : SpinSpace N) :
    ⟪basicRotation p q u, basicRotation p q v⟫_ℝ = u p * v p + u q * v q := by
  rw [basicRotation_apply, basicRotation_apply]
  simp only [axis, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul, ite_true, h, h.symm,
    ite_false]
  ring

theorem inner_basicRotation_left (p q : Fin N) (u v : SpinSpace N) :
    ⟪basicRotation p q u, v⟫_ℝ = u p * v q - u q * v p := by
  rw [basicRotation_apply]
  simp [axis, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left]

theorem basic_form_nonneg {e p q : Fin N} (h : Face.IsMaximal β e μ) (hβ : 0 < β) (hpq : p ≠ q)
    (a : Table) : 0 ≤ tableForm β μ (basicRotation p q) a := by
  have h1 := aligned_variance_le h hβ hpq a
  have h2 : latticeFlow β p q a = tableFlow β (basicRotation p q) a := by
    funext σ
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [current, inner_basicRotation_left, wedge]
    ring
  have h3 : (∫ σ, latticeCost β p q a σ ∂μ.toMeasure) =
      ∑ x ∈ a.support, a x ^ 2 * Ward.contact β μ (basicRotation p q) (basicRotation p q) x.2 := by
    have hc (x : Site × Fin 3) : Continuous fun σ : SpinConfiguration N =>
        ⟪basicRotation p q (σ x.1).val, basicRotation p q (σ (x.1 + Pi.single x.2 1)).val⟫_ℝ :=
      ((basicRotation p q).continuous.comp (Ward.continuous_site _)).inner
        ((basicRotation p q).continuous.comp (Ward.continuous_site _))
    have he (σ : SpinConfiguration N) : latticeCost β p q a σ = ∑ x ∈ a.support, a x ^ 2 * (β *
        ⟪basicRotation p q (σ x.1).val, basicRotation p q (σ (x.1 + Pi.single x.2 1)).val⟫_ℝ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [inner_basicRotation hpq, contact]
      ring
    simp only [he]
    rw [integral_finsetSum _ fun x _ => (integrable (hc x)).const_mul β |>.const_mul (a x ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, integral_const_mul, Ward.integral_contact h.stationary]
  rw [h2, h3] at h1
  rw [tableForm_eq h.stationary]
  exact sub_nonneg.mpr h1

/-- The kernel as a bilinear map of the two generators. -/
def twistLinear (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (i j : Fin 3) (x : Site) :
    (SpinSpace N →L[ℝ] SpinSpace N) →ₗ[ℝ] (SpinSpace N →L[ℝ] SpinSpace N) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun T S => twist β ν T S i j x) (fun _ _ _ => twist_add_left)
    (fun c _ _ => twist_smul_left c) (fun _ _ _ => twist_add_right) fun c _ _ => twist_smul_right c

/-- In an aligned phase different coordinate planes are orthogonal. -/
theorem twist_diagonal {e : Fin N} (h : Face.IsMaximal β e μ) (hβ : 0 < β) (hT : T.adjoint = -T)
    (i j : Fin 3) (x : Site) : twist β μ T T i j x =
      ∑ p : Fin N, ∑ q ∈ Finset.Ioi p, (T (axis p)) q ^ 2 *
        twist β μ (basicRotation p q) (basicRotation p q) i j x := by
  let P : Finset (Σ _ : Fin N, Fin N) := Finset.univ.sigma fun p => Finset.Ioi p
  let c (s : Σ _ : Fin N, Fin N) : ℝ := (T (axis s.1)) s.2
  have hm := (spontaneousMagnetization_mem_Icc N β).1
  have hl : ‖magnetization μ‖ = spontaneousMagnetization N β := by
    rw [h.mean, norm_smul, Real.norm_of_nonneg hm]
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hs : T = ∑ s ∈ P, c s • basicRotation s.1 s.2 := by
    conv_lhs => rw [skew_eq_sum hT]
    exact Finset.sum_sigma' _ _ _
  change twistLinear β μ i j x T T = _
  conv_lhs => rw [hs]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : s.1 < s.2 := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hs).2
  rw [Finset.sum_eq_single_of_mem s hs fun t ht hts => ?_]
  · change c s * (c s * _) = c s ^ 2 * _
    rw [sq, mul_assoc]
    rfl
  · have h2 : t.1 < t.2 := Finset.mem_Ioi.mp (Finset.mem_sigma.mp ht).2
    obtain ⟨a,ha,hf⟩ := exists_flip e h2.ne h1.ne
      (fun h' => hts (Sigma.ext h'.1 (heq_of_eq h'.2)))
      (fun h' => by
        rw [h'.1, h'.2] at h2
        exact h2.asymm h1)
    have hr : rotateLaw (Generator.flip a) μ = μ := by
      refine stabilizer_of_maximal hβ h.stationary h.gibbs hl _ ?_
      rw [h.mean, map_smul]
      exact congrArg _ (flip_fix ha)
    have hz : twistLinear β μ i j x (basicRotation t.1 t.2) (basicRotation s.1 s.2) = 0 :=
      twist_flip_zero hr hf i j x
    rw [hz, mul_zero]

theorem aligned_form_nonneg {e : Fin N} (h : Face.IsMaximal β e μ) (hβ : 0 < β)
    (hT : T.adjoint = -T) (a : Table) : 0 ≤ tableForm β μ T a := by
  have he : tableForm β μ T a = ∑ p : Fin N, ∑ q ∈ Finset.Ioi p, (T (axis p)) q ^ 2 *
      tableForm β μ (basicRotation p q) a := by
    simp only [tableForm, twist_diagonal h hβ hT, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by ring
  rw [he]
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q hq => mul_nonneg (sq_nonneg _)
    (basic_form_nonneg h hβ (Finset.mem_Ioi.mp hq).ne a)

/-- The twist form of one skew generator is nonnegative in every phase. -/
theorem tableForm_nonneg (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (a : Table) :
    0 ≤ tableForm β ν T a := by
  let e : Fin N := ⟨0, N.property⟩
  let w : SpinSpace N := spontaneousMagnetization N β • EuclideanSpace.single e 1
  have hw : ‖magnetization ν‖ = ‖w‖ := by
    simp [w, norm_smul, EuclideanSpace.single, PiLp.norm_single, hν.length,
      Real.norm_of_nonneg (spontaneousMagnetization_mem_Icc N β).1]
  let U := (ℝ ∙ (magnetization ν - w))ᗮ.reflection
  have hu : U (magnetization ν) = w := Submodule.reflection_sub hw
  have ha : Face.IsMaximal β e (rotateLaw U ν) :=
    .of_mean (stationary_rotate U hν.stationary) (gibbs_rotate U hν.gibbs)
      ((magnetization_rotate U ν).trans hu)
  have h := aligned_form_nonneg ha hβ (conjugate_skew U hT) a
  simpa only [tableForm, twist_rotate] using h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
