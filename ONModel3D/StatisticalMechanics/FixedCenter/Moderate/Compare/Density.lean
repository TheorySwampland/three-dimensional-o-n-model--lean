module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Series
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Smooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The variance of the total weight of a pendant projection over the lattice spins,
uniformly in the projection, research/critical-state/work/moderate.md, section 1,
item 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram Filter
open Large.Sign (View view)
open Large.Plane (radius radius_nonneg)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace Topology ComplexConjugate

variable {N : ℕ+} {a b : Fin N}

/-- The coordinates outside the plane, read from the coordinates outside the empty axis. -/
def narrow (a b : Fin N) : View b →L[ℝ] Transverse a b :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun k => v ⟨k.val, k.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem narrow_apply (v : View b) (k : Residual a b) : narrow a b v k = v ⟨k.val, k.2.2⟩ := rfl

theorem norm_narrow_le (v : View b) : ‖narrow a b v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  let e : Residual a b ↪ {k : Fin N // k ≠ b} :=
    ⟨fun k => ⟨k.val, k.2.2⟩, fun k l h => Subtype.ext (congrArg (fun x => x.val) h)⟩
  have h := Finset.sum_map Finset.univ e fun k => v k ^ 2
  refine (h.symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => sq_nonneg _))

theorem narrow_view (s : Spin N) : narrow a b (view b s) = (spinProj a b s).val := rfl

/-- The smooth readings which approximate the weight of the projection `z`. -/
def sample (z : Disc a b) (n : ℕ) (v : View b) : ℝ :=
  Real.exp ⟪z.val, narrow a b v⟫_ℝ * partialSum (discRadius z) n (1 - ‖narrow a b v‖ ^ 2)

theorem discRadius_le_one (z : Disc a b) : discRadius z ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))

/-- The derivative of the approximating reading. -/
def sampleSlope (z : Disc a b) (n : ℕ) (v : View b) : View b →L[ℝ] ℝ :=
  Real.exp ⟪z.val, narrow a b v⟫_ℝ •
      (partialSlope (discRadius z) n (1 - ‖narrow a b v‖ ^ 2) •
        -(2 • (innerSL ℝ (narrow a b v)).comp (narrow a b))) +
    partialSum (discRadius z) n (1 - ‖narrow a b v‖ ^ 2) •
      (Real.exp ⟪z.val, narrow a b v⟫_ℝ • (innerSL ℝ z.val).comp (narrow a b))

theorem hasFDerivAt_sample (z : Disc a b) (n : ℕ) (v : View b) :
    HasFDerivAt (sample z n) (sampleSlope z n v) v := by
  have h1 : HasFDerivAt (fun v => ⟪z.val, narrow a b v⟫_ℝ)
      ((innerSL ℝ z.val).comp (narrow a b)) v := ((innerSL ℝ z.val).comp (narrow a b)).hasFDerivAt
  have h2 : HasFDerivAt (fun v => 1 - ‖narrow a b v‖ ^ 2)
      (-(2 • (innerSL ℝ (narrow a b v)).comp (narrow a b))) v :=
    ((narrow a b).hasFDerivAt.norm_sq).const_sub 1
  exact h1.exp.mul ((hasDerivAt_partialSum _ n _).comp_hasFDerivAt v h2)

theorem contDiff_sample (z : Disc a b) (n : ℕ) : ContDiff ℝ 1 (sample z n) := by
  unfold sample partialSum
  exact (contDiff_const.inner ℝ (narrow a b).contDiff).exp.mul (ContDiff.sum fun k _ =>
    contDiff_const.mul ((contDiff_const.sub ((narrow a b).contDiff.norm_sq ℝ)).pow k))

theorem sample_range (z : Disc a b) {v : View b} (hv : ‖v‖ ≤ 1) :
    Real.exp ⟪z.val, narrow a b v⟫_ℝ ≤ Real.exp 1 ∧ 0 ≤ 1 - ‖narrow a b v‖ ^ 2 ∧
      1 - ‖narrow a b v‖ ^ 2 ≤ 1 ∧ ‖narrow a b v‖ ≤ 1 := by
  have h1 : ‖narrow a b v‖ ≤ 1 := (norm_narrow_le v).trans hv
  refine ⟨Real.exp_le_exp.mpr ((real_inner_le_norm _ _).trans ?_),
    sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) h1), sub_le_self _ (sq_nonneg _), h1⟩
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (disc_norm_le z)

theorem norm_narrow_operator_le : ‖narrow a b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact norm_narrow_le v

theorem norm_fderiv_sample_le (z : Disc a b) (n : ℕ) {v : View b} (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℝ (sample z n) v‖ ≤ 3 * Real.exp 1 ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := sample_range (a := a) z hv
  have hr := discRadius_nonneg z
  have hr1 := discRadius_le_one z
  have h5 := abs_partialSum_le hr hr1 h2 h3 n
  have h6 := abs_partialSlope_le hr hr1 h2 h3 n
  have hc (x : Transverse a b) (hx : ‖x‖ ≤ 1) : ‖(innerSL ℝ x).comp (narrow a b)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) norm_narrow_operator_le).trans hx
  have he := Real.exp_pos (1:ℝ)
  rw [(hasFDerivAt_sample z n v).fderiv, sampleSlope]
  refine (norm_add_le _ _).trans ?_
  have h7 : ‖Real.exp ⟪z.val, narrow a b v⟫_ℝ •
      (partialSlope (discRadius z) n (1 - ‖narrow a b v‖ ^ 2) •
        -(2 • (innerSL ℝ (narrow a b v)).comp (narrow a b)))‖ ≤ Real.exp 1 * (Real.exp 1 * 2) := by
    rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    refine mul_le_mul h1 (mul_le_mul h6 ?_ (norm_nonneg _) he.le) (by positivity) he.le
    rw [two_nsmul]
    exact (norm_add_le _ _).trans (by linarith only [hc _ h4])
  have h8 : ‖partialSum (discRadius z) n (1 - ‖narrow a b v‖ ^ 2) •
      (Real.exp ⟪z.val, narrow a b v⟫_ℝ • (innerSL ℝ z.val).comp (narrow a b))‖ ≤
        Real.exp 1 * (Real.exp 1 * 1) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul h5 (mul_le_mul h1 (hc _ (disc_norm_le z)) (norm_nonneg _) he.le)
      (by positivity) he.le
  linarith only [h7, h8]

theorem abs_sample_le (z : Disc a b) (n : ℕ) (s : Spin N) :
    |sample z n (view b s)| ≤ Real.exp 1 ^ 2 := by
  obtain ⟨h1, h2, h3, _⟩ := sample_range (a := a) z (Large.Sign.norm_view_le s)
  rw [sq (Real.exp 1), sample, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul h1 (abs_partialSum_le (discRadius_nonneg z) (discRadius_le_one z) h2 h3 n)
    (abs_nonneg _) (Real.exp_pos _).le

theorem tendsto_sample (hab : a ≠ b) (z : Disc a b) (s : Spin N) :
    Tendsto (fun n => sample z n (view b s)) atTop (𝓝 (density hab z s)) := by
  have h1 : density hab z s = Real.exp ⟪z.val, (spinProj a b s).val⟫_ℝ *
      ∫ x, Real.exp (discRadius z * (‖coord a b s‖ * XY.re x)) ∂XY.uniform := by
    rw [← integral_phase (coord a b s) fun r => Real.exp (discRadius z * r), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← Real.exp_add, inner_split hab, spinProj_joinSpin, coord_joinSpin, map_mul,
      Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul, real_inner_comm]
  rw [h1]
  simp only [sample, narrow_view, ← norm_coord_sq hab]
  exact (tendsto_partialSum _ _).const_mul _

theorem tendsto_mean {I : Type} [Fintype I] {H : (I → Spin N) → ℝ} (hH : Continuous H) {C : ℝ}
    {F : ℕ → (I → Spin N) → ℝ} {G : (I → Spin N) → ℝ} (hF : ∀ n, Continuous (F n))
    (hC : ∀ n σ, |F n σ| ≤ C) (hG : ∀ σ, Tendsto (fun n => F n σ) atTop (𝓝 (G σ))) :
    Tendsto (fun n => mean H (F n)) atTop (𝓝 (mean H G)) := by
  refine Tendsto.div_const (tendsto_integral_of_dominated_convergence
    (fun σ => C * Real.exp (H σ)) (fun n => ((hF n).mul hH.rexp).aestronglyMeasurable)
    ((continuous_const.mul hH.rexp).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun n => ae_of_all _ fun σ => ?_) (ae_of_all _ fun σ => (hG σ).mul_const _)) _
  change ‖F n σ * Real.exp (H σ)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (hC n σ) (Real.exp_pos _).le

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {β s h : ℝ}

/-- Item 3 for the weights of the pendant projections, uniformly in the projection. -/
theorem density_variance_le (hab : a ≠ b) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) (p : Site →+ T) (hp : ∀ k, p (Pi.single k 1) ≠ 0) (z : Disc a b) :
    covariance (pendantAction β p a b s h) (fun σ => ∑ x, density hab z (σ (.inl x)))
        (fun σ => ∑ x, density hab z (σ (.inl x))) ≤
      (3 * Real.exp 1 ^ 2) ^ 2 * (Fintype.card T / (floor N * h)) := by
  let F (n : ℕ) (σ : Vertex T → Spin N) : ℝ := ∑ x, sample z n (view b (σ (.inl x)))
  let G (σ : Vertex T → Spin N) : ℝ := ∑ x, density hab z (σ (.inl x))
  let C : ℝ := ∑ _x : T, Real.exp 1 ^ 2
  have hH := continuous_pendant β p a b s h
  have hF (n : ℕ) : Continuous (F n) := continuous_finsetSum _ fun x _ =>
    (contDiff_sample z n).continuous.comp (Large.Sign.continuous_view.comp (continuous_apply _))
  have hC (n : ℕ) (σ : Vertex T → Spin N) : |F n σ| ≤ C :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => abs_sample_le z n _)
  have hG (σ : Vertex T → Spin N) : Tendsto (fun n => F n σ) atTop (𝓝 (G σ)) :=
    tendsto_finsetSum _ fun x _ => tendsto_sample hab z _
  have h1 := tendsto_mean hH hF hC hG
  have h2 := tendsto_mean hH (F := fun n σ => F n σ * F n σ) (G := fun σ => G σ * G σ) (C := C * C)
    (fun n => (hF n).mul (hF n)) (fun n σ => by
      rw [abs_mul]
      exact mul_le_mul (hC n σ) (hC n σ) (abs_nonneg _) ((abs_nonneg _).trans (hC n σ)))
    fun σ => (hG σ).mul (hG σ)
  refine le_of_tendsto (h2.sub (h1.mul h1)) (Eventually.of_forall fun n => ?_)
  exact smooth_variance_le isOpen_univ (Set.subset_univ _) (contDiff_sample z n).contDiffOn hab hβ hs
    hs1 hh hh1 p hp fun v hv => norm_fderiv_sample_le z n (mem_closedBall_zero_iff.mp hv)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
