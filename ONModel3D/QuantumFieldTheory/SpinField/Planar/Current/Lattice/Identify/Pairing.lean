module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Read

/-!
# The L² bound for a local function of finitely many windows
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Stress
open Critical.Interaction hiding radius
open Scaling QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress.Geometry
open Stress.Insertion.Radial (state)
open Stress.Shear.Net (Space Inside localSpace)
open Stress.Shear.Net.Pair
open Stress.Shear.Net.Window (contraction contraction_norm)
open Stress.Shear.Positive (places)
open Current.SpinOne (labels sign)
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ ε A : ℝ} {x : Point 2} {r : Spacing} {f g : RealTest}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {J : Type} [Fintype J] {b : J → SpinTest 2}

/-- Two windows of different colors, antisymmetric in the colors. -/
def crossed (f g : RealTest) (ω : Field 2) : ℝ :=
  ω (componentTest 0 f) * ω (componentTest 1 g) - ω (componentTest 1 f) * ω (componentTest 0 g)

/-- The exterior norm of the antisymmetric pair seen from a ball. -/
def visible (K : Kernel 2) (Δ : ℝ) (x : Point 2) (r : ℝ) (y : Config 2 2) : ℝ :=
  Shear.Net.Pair.weight Δ (relative x y) * (r ^ (2 * Δ) *
    ‖wedge (magneticExtension K) Δ (places (relative x y).1 (relative x y).2 r)‖)

theorem space_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (Q : localSpace μ x r.val) (hf : Far x r f g)
    (he : ∀ y, Supported f g y → visible K Δ x r.val y ≤ ε) :
    |⟪(Q : Space μ), Shear.Net.Law.product hm ![componentTest 0 f, componentTest 1 g]⟫ -
      ⟪(Q : Space μ), Shear.Net.Law.product hm ![componentTest 1 f, componentTest 0 g]⟫| ≤
      ‖Q‖ * ε * ((∫ y, |f y|) * ∫ y, |g y|) := by
  have hc := magneticExtension_conformal hν hS h
  let V := contraction hν hS h hm x r Q
  have h₀ : ⟪(Q : Space μ), Shear.Net.Law.product hm ![componentTest 0 f, componentTest 1 g]⟫ =
      ∫ y, answer K Δ V x r.val f g ![0, 1] y := label_read hν hS h hm Q hf (labels 0)
  have h₁ : ⟪(Q : Space μ), Shear.Net.Law.product hm ![componentTest 1 f, componentTest 0 g]⟫ =
      ∫ y, answer K Δ V x r.val f g ![1, 0] y := label_read hν hS h hm Q hf (labels 1)
  rw [h₀, h₁, ← integral_sub (answer_integrable hc hf V _) (answer_integrable hc hf V _),
    ← Real.norm_eq_abs, ← mass_norm, mul_comm (‖Q‖ * ε), ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((mass_integrable hf.left hf.right).norm.mul_const _)
    (.of_forall fun y => ?_)
  have hw : answer K Δ V x r.val f g ![0, 1] y - answer K Δ V x r.val f g ![1, 0] y =
      mass f g y * (Shear.Net.Pair.weight Δ (relative x y) * (r.val ^ (2 * Δ) *
        ⟪V, wedge (magneticExtension K) Δ
          (places (relative x y).1 (relative x y).2 r.val)⟫)) := by
    simp only [answer, wedge, Fin.sum_univ_two, sign, labels, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_smul, neg_one_smul, ← sub_eq_add_neg, inner_sub_right]
    ring
  rw [hw, norm_mul]
  by_cases hz : mass f g y = 0
  · simp [hz]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hy := he y (mass_support f g (subset_tsupport _ hz))
  have hr := Real.rpow_nonneg r.property.le (2 * Δ)
  have hu := weight_nonneg Δ (relative x y)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hr]
  calc
    _ ≤ Shear.Net.Pair.weight Δ (relative x y) * (r.val ^ (2 * Δ) * (‖V‖ *
        ‖wedge (magneticExtension K) Δ
          (places (relative x y).1 (relative x y).2 r.val)‖)) := by
      gcongr
      exact abs_real_inner_le_norm _ _
    _ = ‖V‖ * visible K Δ x r.val y := by unfold visible; ring
    _ ≤ ‖Q‖ * ε := mul_le_mul (contraction_norm hν hS h hm x r Q) hy
      (mul_nonneg hu (mul_nonneg hr (norm_nonneg _))) (norm_nonneg _)

/-- The reading of a bounded function of windows in the ball. -/
theorem window_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hb : ∀ i, Inside x r.val (b i))
    {F : (J → ℝ) → ℝ} (hF : Measurable F)
    (hP : MemLp (fun ω : Field 2 => F fun i => ω (b i)) 2 μ.toMeasure) (hA : 0 ≤ A)
    (hs : (∫ ω : Field 2, (F fun i => ω (b i)) ^ 2 ∂μ.toMeasure) ≤ A ^ 2)
    (hf : Far x r f g) (hε : 0 ≤ ε)
    (he : ∀ y, Supported f g y → visible K Δ x r.val y ≤ ε) :
    |∫ ω : Field 2, (F fun i => ω (b i)) * crossed f g ω ∂μ.toMeasure| ≤
      A * ε * ((∫ y, |f y|) * ∫ y, |g y|) := by
  have hr := Shear.Net.Window.regular hν hS h
  have hm := hr.products
  let Q : localSpace μ x r.val := ⟨hP.toLp _, Shear.Net.Law.local_mem hr hb hF hP⟩
  have hi (c d : SpinTest 2) : ⟪(Q : Space μ), Shear.Net.Law.product hm ![c, d]⟫ =
      ∫ ω : Field 2, (F fun i => ω (b i)) * (ω c * ω d) ∂μ.toMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hP.coeFn_toLp, Shear.Net.Law.product_ae hm ![c, d]] with ω h₁ h₂
    rw [h₂]
    change inner ℝ (hP.toLp _ ω) _ = _
    rw [h₁, Real.inner_apply, Fin.prod_univ_two]
    rfl
  have hint (c d : SpinTest 2) :
      Integrable (fun ω : Field 2 => (F fun i => ω (b i)) * (ω c * ω d)) μ.toMeasure := by
    have hq := Shear.Net.Law.memLp_product hm ![c, d]
    refine (hP.integrable_mul hq).congr (.of_forall fun ω => ?_)
    simp [Fin.prod_univ_two]
  have hn : ‖Q‖ ≤ A := by
    change ‖hP.toLp _‖ ≤ A
    refine le_of_sq_le_sq ?_ hA
    rw [← real_inner_self_eq_norm_sq, Shear.Net.Law.inner_toLp]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hs
    filter_upwards [hP.coeFn_toLp] with ω hω
    rw [hω, sq]
  have hb' := space_bound hν hS h hm Q hf he
  rw [hi, hi, ← integral_sub (hint _ _) (hint _ _)] at hb'
  simp only [← mul_sub] at hb'
  refine hb'.trans ?_
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
