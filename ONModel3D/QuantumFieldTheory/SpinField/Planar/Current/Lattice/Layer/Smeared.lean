module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Uniform

/-!
# Smeared lattice fields

The lattice field on a compact test is a planar field on every finite
region that contains the test. Its exponential moments in the free
state are bounded uniformly in the spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter Set StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Critical.Interaction Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open NonGaussian.Bridge.Prediction (coord)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

/-- The weights of the normalized field on a test. -/
def load (z : Spacing → Spacing) (a : Spacing) (f : SpinTest 2) (x : Site) (c : Fin 2) : ℝ :=
  mesh z a * f (fun i => a.val * (x i : ℝ)) c

theorem load_loaded (z : Spacing → Spacing) (f : SpinTest 2) (hf : HasCompactSupport ⇑f) :
    ∃ B R : ℝ, 0 < B ∧ ∀ a c, Loaded z a B R fun x => load z a f x c := by
  obtain ⟨B, hB⟩ := hf.exists_bound_of_continuous f.continuous
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max 1 B, R, one_pos.trans_le (le_max_left _ _), fun a c => ⟨fun x => ?_, fun x hx => ?_⟩⟩
  · rw [load, abs_mul, abs_of_pos (mesh_pos z a), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (mesh_pos z a).le
    exact ((PiLp.norm_apply_le (f fun i => a.val * (x i : ℝ)) c).trans (hB _)).trans
      (le_max_right _ _)
  · let y : Fin 3 → ℝ := fun i => a.val * (x i : ℝ)
    have hy : f y ≠ 0 := fun h₀ => hx (by
      have hz : f y c = 0 := by
        rw [h₀]
        rfl
      exact mul_eq_zero_of_right (mesh z a) hz)
    have hn := hR (subset_tsupport _ (Function.mem_support.mpr hy))
    rw [mem_closedBall_zero_iff] at hn
    have hd : ‖x‖ ≤ R / a.val := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg ((norm_nonneg _).trans hn)
        a.property.le)).mpr fun i => (le_div_iff₀ a.property).mpr ?_
      have hi := (norm_le_pi_norm y i).trans hn
      change ‖a.val * (x i : ℝ)‖ ≤ R at hi
      rw [norm_mul, Real.norm_of_nonneg a.property.le] at hi
      rw [mul_comm]
      exact hi
    rw [mul_comm]
    exact (le_div_iff₀ a.property).mp hd

/-- On a region that contains the test, the field is a planar field. -/
theorem smeared_plane (hS : IsRawField S) (a : Spacing) (f : SpinTest 2) (Λ : Finset Site)
    (hΛ : ∀ x c, load z a f x c ≠ 0 → x ∈ Λ) (σ : SpinConfiguration 2) :
    (z a).val * S a σ f = plane (fun x : ↥Λ => load z a f x.val) fun x => σ x.val := by
  have hs := (hS a).2 σ f
  have hc (x : Site) (hx : x ∉ Λ) (c : Fin 2) : f (fun i => a.val * (x i : ℝ)) c = 0 := by
    by_contra h₀
    exact hx (hΛ x c (mul_ne_zero (mesh_pos z a).ne' h₀))
  have hi (x : Site) : ⟪f (fun i => a.val * (x i : ℝ)), (σ x).val⟫_ℝ =
      ∑ c : Fin 2, f (fun i => a.val * (x i : ℝ)) c * (σ x).val c := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hu := hs.unique (hasSum_sum_of_ne_finset_zero (s := Λ) fun x hx => by
    rw [hi, Finset.sum_eq_zero fun c _ => by rw [hc x hx c, zero_mul], mul_zero])
  rw [hu, plane, ← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hi, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [load, mesh, coord]
  ring

theorem window_finite (a : Spacing) (R : ℝ) : {x : Site | a.val * ‖x‖ ≤ R}.Finite := by
  refine (isCompact_closedBall (0 : Site) (R / a.val)).finite_of_discrete.subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, le_div_iff₀ a.property, mul_comm]
  exact hx

private theorem exp_abs_le (p x y : ℝ) (hp : 0 ≤ p) : Real.exp (p * |x + y|) ≤
    1 / 2 * (Real.exp (2 * p * x) + Real.exp (-(2 * p) * x) +
      (Real.exp (2 * p * y) + Real.exp (-(2 * p) * y))) := by
  have ha (x : ℝ) : Real.exp (p * |x|) ^ 2 ≤ Real.exp (2 * p * x) + Real.exp (-(2 * p) * x) := by
    rw [← Real.exp_natCast_mul]
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, show ((2 : ℕ) : ℝ) * (p * x) = 2 * p * x by push_cast; ring]
      linarith [Real.exp_pos (-(2 * p) * x)]
    · rw [h, show ((2 : ℕ) : ℝ) * (p * -x) = -(2 * p) * x by push_cast; ring]
      linarith [Real.exp_pos (2 * p * x)]
  have h₁ : Real.exp (p * |x + y|) ≤ Real.exp (p * |x|) * Real.exp (p * |y|) := by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp)
  nlinarith [ha x, ha y, sq_nonneg (Real.exp (p * |x|) - Real.exp (p * |y|))]

/-- All exponential moments of the normalized field are uniformly bounded. -/
theorem exponential_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (f : SpinTest 2)
    (hf : HasCompactSupport ⇑f) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot,
      Integrable (fun σ => Real.exp (p * |(z a).val * S a σ f|)) ν.toMeasure ∧
        (∫ σ, Real.exp (p * |(z a).val * S a σ f|) ∂ν.toMeasure) ≤ C := by
  obtain ⟨B, R, hB, hl⟩ := load_loaded z f hf
  obtain ⟨C, hC, hc⟩ := form_bound hν hS h (B := 2 * p * B) (by positivity) R
  refine ⟨2 * Real.exp (C / 4), by positivity, ?_⟩
  filter_upwards [hc] with a ha
  let Y := (window_finite a R).toFinset
  have hY (x : Site) (c : Fin 2) (hx : load z a f x c ≠ 0) : x ∈ Y :=
    (window_finite a R).mem_toFinset.mpr ((hl a c).support x hx)
  let X (c : Fin 2) (σ : SpinConfiguration 2) : ℝ := ∑ x ∈ Y, load z a f x c * (σ x).val c
  have hX (c : Fin 2) : Continuous (X c) := by
    refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
    exact (EuclideanSpace.proj c).continuous.comp (continuous_apply x).subtypeVal
  have he (σ : SpinConfiguration 2) : (z a).val * S a σ f = X 0 σ + X 1 σ := by
    rw [smeared_plane hS a f Y hY, plane]
    change (∑ x : ↥Y, ∑ c, load z a f x.val c * (σ x.val).val c) = _
    rw [Finset.sum_coe_sort Y fun x => ∑ c, load z a f x c * (σ x).val c]
    simp only [Fin.sum_univ_two, Finset.sum_add_distrib, X]
  have hi {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (s : ℝ) (hs : |s| = 2 * p) (c : Fin 2) :
      (∫ σ, Real.exp (s * X c σ) ∂ν.toMeasure) ≤ Real.exp (C / 4) := by
    have hw : Loaded z a (2 * p * B) R fun x => s * load z a f x c := by
      constructor
      · intro x
        rw [abs_mul, hs]
        exact (mul_le_mul_of_nonneg_left ((hl a c).bound x)
          (by positivity : 0 ≤ 2 * p)).trans_eq (by ring)
      · exact fun x hx => (hl a c).support x (right_ne_zero_of_mul hx)
    have hq := (Mesh.input_of_free hν).pressure c Y fun x => s * load z a f x c
    simp only [X, Finset.mul_sum, ← mul_assoc]
    refine hq.trans (Real.exp_le_exp.mpr ?_)
    have hn : 2 * (((2 : ℕ+) : ℕ) : ℝ) = 4 := by norm_num
    rw [hn]
    exact div_le_div_of_nonneg_right (ha Y _ hw) (by norm_num)
  have hE (s : ℝ) (c : Fin 2) : Integrable (fun σ => Real.exp (s * X c σ)) ν.toMeasure :=
    hi (Real.continuous_exp.comp (continuous_const.mul (hX c)))
  have hm : Continuous fun σ : SpinConfiguration 2 => Real.exp (p * |X 0 σ + X 1 σ|) :=
    Real.continuous_exp.comp (continuous_const.mul ((hX 0).add (hX 1)).abs)
  simp only [he]
  refine ⟨hi hm, ?_⟩
  have hu := integral_mono (hi hm) ((((hE (2 * p) 0).add (hE (-(2 * p)) 0)).add
    ((hE (2 * p) 1).add (hE (-(2 * p)) 1))).const_mul (1 / 2 : ℝ))
    fun σ => exp_abs_le p (X 0 σ) (X 1 σ) hp.le
  refine hu.trans ?_
  have e₁ := integral_add (hE (2 * p) 0) (hE (-(2 * p)) 0)
  have e₂ := integral_add (hE (2 * p) 1) (hE (-(2 * p)) 1)
  have e₃ := integral_add ((hE (2 * p) 0).add (hE (-(2 * p)) 0))
    ((hE (2 * p) 1).add (hE (-(2 * p)) 1))
  simp only [Pi.add_apply] at e₃ ⊢
  rw [integral_const_mul, e₃, e₁, e₂]
  have h₂ : |2 * p| = 2 * p := abs_of_pos (by positivity)
  have h₃ : |-(2 * p)| = 2 * p := by rw [abs_neg, h₂]
  linarith [hb _ h₂ 0, hb _ h₃ 0, hb _ h₂ 1, hb _ h₃ 1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
