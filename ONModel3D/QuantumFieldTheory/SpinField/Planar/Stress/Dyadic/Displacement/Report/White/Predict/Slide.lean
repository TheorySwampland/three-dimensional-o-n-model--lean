module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import MaximalCorrelation.Covariance

/-!
# A reflected likelihood bound for adding a thin outer layer
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price


open MeasureTheory NonGaussian Critical Matrix Gaussian
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection sq_le_of_quadratic)
open Shell

variable {I : Type} [Fintype I] {P U : SpinConfiguration 2 → Table I}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℤ} {A B : Finset Site}
    {M : ℝ} {q : Table I → ℝ}

private theorem integrate_square {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (g₀ : ∀ ω, 0 ≤ g ω) (h₀ : ∀ ω, 0 ≤ h ω)
    (he : ∀ ω, (f ω)^2 ≤ g ω * h ω) :
    (∫ ω, f ω ∂μ)^2 ≤ (∫ ω, g ω ∂μ) * (∫ ω, h ω ∂μ) := by
  apply sq_le_of_quadratic
  intro t
  have hu : ∀ ω, 0 ≤ g ω * (t*t) + (2 * f ω) * t + h ω := by
    intro ω
    rcases (g₀ ω).eq_or_lt with hz|hp
    · have hx := he ω
      rw [← hz,zero_mul] at hx
      have hw := sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _))
      simpa only [← hz,hw,zero_mul,mul_zero,zero_add] using h₀ ω
    · refine nonneg_of_mul_nonneg_right ?_ hp
      nlinarith only [he ω, sq_nonneg (g ω * t + f ω)]
  have hi := integral_nonneg (μ := μ) (f := fun ω => g ω * (t*t) + (2 * f ω) * t + h ω) hu
  erw [integral_add ((hg.mul_const _).add ((hf.const_mul _).mul_const _)) hh,
    integral_add (hg.mul_const _) ((hf.const_mul _).mul_const _),
    integral_mul_const, integral_mul_const, integral_const_mul] at hi
  exact hi

private theorem pair_bound (hν : IsFreeBoundaryState betaChi ν)
    {G : Observable} (hg : IsBoundedObservable G) (a : ℤ) :
    Slide.pair ν 0 a G G ≤ ∫ σ, (G σ)^2 ∂ν.toMeasure := by
  let J := Slide.flip 0 a G
  have hj : IsBoundedObservable J := Slide.bounded_flip hg 0 a
  have he : (∫ σ, J σ * J σ ∂ν.toMeasure) = ∫ σ, G σ * G σ ∂ν.toMeasure :=
    Transfer.invariant ((Normal.axis 0).mirror_preserving (Threshold.reflected hν).1 (2*a))
      (hg.mul hg).1
  have hi := integral_mono (((hg.mul hj).integrable ν).const_mul 2)
    (((hg.mul hg).integrable ν).add ((hj.mul hj).integrable ν))
    (fun σ => by
      change 2*(G σ * J σ) ≤ G σ * G σ + J σ * J σ
      nlinarith only [sq_nonneg (G σ - J σ)])
  change (∫ σ, 2*(G σ * J σ) ∂ν.toMeasure) ≤
    ∫ σ, G σ * G σ + J σ * J σ ∂ν.toMeasure at hi
  erw [integral_const_mul, integral_add ((hg.mul hg).integrable ν) ((hj.mul hj).integrable ν), he] at hi
  change (∫ σ, G σ * J σ ∂ν.toMeasure) ≤ _
  simp only [sq]
  linarith only [hi]

private theorem point (hν : IsFreeBoundaryState betaChi ν)
    (hp : ∀ x ∈ A, x 0 ≤ a) (hu : ∀ x ∈ B, a ≤ x 0)
    (hP : Continuous P) (hU : Continuous U) (hp' : DependsOn P (A : Set Site))
    (hu' : DependsOn U (B : Set Site)) (hq : Gap.Report.Test q M) (z : Table I) :
    (∫ σ, q (z + P σ) * likelihood (U σ) z ∂ν.toMeasure)^2 ≤
      (∫ σ, likelihood (U σ) z * likelihood (U (σ ∘ axisReflection 0 (2*a))) z ∂ν.toMeasure) *
      (∫ σ, q (z + P σ)^2 ∂ν.toMeasure) := by
  let G : Observable := fun σ => q (z + P σ)
  let F : Observable := fun σ => likelihood (U σ) z
  have hg : Slide.Local (Slide.lower 0 a) G := by
    refine ⟨⟨hq.1.comp (measurable_const.add hP.measurable), M, fun σ => hq.2 _⟩,
      (A : Set Site), A.finite_toSet, fun x hx => hp x hx, ?_⟩
    intro σ τ h
    exact congrArg (fun v => q (z + v)) (hp' h)
  have hf : Slide.Local (Slide.upper 0 a) F := by
    have hc : Continuous F := likelihood_continuous.comp (hU.prodMk continuous_const)
    refine ⟨.of_continuous hc, (B : Set Site), B.finite_toSet, fun x hx => hu x hx, ?_⟩
    intro σ τ h
    exact congrArg (fun v => likelihood v z) (hu' h)
  have hr := (Threshold.reflected hν).1
  have hv := (Slide.pair_sq_le hr le_rfl hg hf).trans
    (mul_le_mul_of_nonneg_right (pair_bound hν hg.1 a) (hf.nonneg hr le_rfl))
  rw [mul_comm] at hv
  unfold Slide.pair Slide.raw Slide.flip Normal.reflect at hv
  rw [Normal.axis_mirror] at hv
  exact hv

private theorem weighted_read (hq : Gap.Report.Test q M) (u p : Table I) :
    (∫ z, q (z + p) * likelihood u z ∂law I) = smooth q (p+u) := by
  have h : Measurable (fun z => q (z + p)) := hq.1.comp (measurable_id.add measurable_const)
  simp_rw [mul_comm _ (likelihood u _)]
  rw [likelihood_read u h]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change q (z + u + p) = q (z + (p+u))
  rw [add_assoc, add_comm u p]

private theorem mirrored (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : ℤ)
    (hU : Continuous U) :
    Integrable (fun p : SpinConfiguration 2 × Table I =>
      likelihood (U p.1) p.2 * likelihood (U (p.1 ∘ axisReflection 0 (2*a))) p.2)
      (ν.toMeasure.prod (law I)) := by
  have hc : Continuous (fun σ : SpinConfiguration 2 => U (σ ∘ axisReflection 0 (2*a))) :=
    hU.comp (continuous_pi fun _ => continuous_apply _)
  have hm : Measurable (fun p : SpinConfiguration 2 × Table I =>
      likelihood (U p.1) p.2 * likelihood (U (p.1 ∘ axisReflection 0 (2*a))) p.2) :=
    (measurable_observation hU.measurable).mul (measurable_observation hc.measurable)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall (fun σ => integrable_pair (U σ) (U (σ ∘ axisReflection 0 (2*a)))),?_⟩
  simp only [Real.norm_eq_abs, abs_of_pos
    (mul_pos (likelihood_pos _ _) (likelihood_pos _ _)), likelihood_overlap]
  have hx : Continuous (fun σ : SpinConfiguration 2 =>
      Real.exp (U σ ⬝ᵥ U (σ ∘ axisReflection 0 (2*a)))) := by
    have hh : Continuous (fun p : Table I × Table I => Real.exp (p.1 ⬝ᵥ p.2)) := by
      unfold dotProduct
      fun_prop
    exact hh.comp (hU.prodMk hc)
  exact hx.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)


/-- The past signal and the added signal need only lie on opposite sides
of a site mirror. Their noisy coordinates may have arbitrary overlap. -/
theorem slide (hν : IsFreeBoundaryState betaChi ν)
    (hp : ∀ x ∈ A, x 0 ≤ a) (hu : ∀ x ∈ B, a ≤ x 0)
    (hP : Continuous P) (hU : Continuous U) (hp' : DependsOn P (A : Set Site))
    (hu' : DependsOn U (B : Set Site)) (hq : Gap.Report.Test q M) :
    (∫ σ, smooth q (P σ + U σ) ∂ν.toMeasure)^2 ≤
      (∫ σ, Real.exp (U σ ⬝ᵥ U (σ ∘ axisReflection 0 (2*a))) ∂ν.toMeasure) *
      (∫ σ, smooth (fun z => (q z)^2) (P σ) ∂ν.toMeasure) := by
  let f (σ : SpinConfiguration 2) (z : Table I) := q (z + P σ) * likelihood (U σ) z
  let g (σ : SpinConfiguration 2) (z : Table I) :=
    likelihood (U σ) z * likelihood (U (σ ∘ axisReflection 0 (2*a))) z
  let h (σ : SpinConfiguration 2) (z : Table I) := q (z + P σ)^2
  have hq' : Gap.Report.Test (fun p : SpinConfiguration 2 × Table I => q (p.2 + P p.1)) M :=
    hq.comp (measurable_snd.add (hP.measurable.comp measurable_fst))
  have hf : Integrable (Function.uncurry f) (ν.toMeasure.prod (law I)) :=
    (integral_observation ν.toMeasure hU.measurable).bdd_mul hq'.1.aestronglyMeasurable
      (c := M) (.of_forall fun p => (Real.norm_eq_abs _).le.trans (hq'.2 p))
  have hg : Integrable (Function.uncurry g) (ν.toMeasure.prod (law I)) := mirrored ν a hU
  have hh : Integrable (Function.uncurry h) (ν.toMeasure.prod (law I)) :=
    (Flow.square hq').integrable _
  have hcs := integrate_square hf.integral_prod_right hg.integral_prod_right hh.integral_prod_right
    (fun _ => integral_nonneg fun _ => (mul_pos (likelihood_pos _ _) (likelihood_pos _ _)).le)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (point hν hp hu hP hU hp' hu' hq)
  change (∫ z, ∫ σ, f σ z ∂ν.toMeasure ∂law I)^2 ≤
    (∫ z, ∫ σ, g σ z ∂ν.toMeasure ∂law I) *
    (∫ z, ∫ σ, h σ z ∂ν.toMeasure ∂law I) at hcs
  rw [← integral_integral_swap hf, ← integral_integral_swap hg, ← integral_integral_swap hh] at hcs
  have hf' (σ : SpinConfiguration 2) :
      (∫ z, f σ z ∂law I) = smooth q (P σ + U σ) := weighted_read hq _ _
  have hg' (σ : SpinConfiguration 2) :
      (∫ z, g σ z ∂law I) = Real.exp (U σ ⬝ᵥ U (σ ∘ axisReflection 0 (2*a))) :=
    likelihood_overlap _ _
  simp only [hf',hg'] at hcs
  exact hcs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
