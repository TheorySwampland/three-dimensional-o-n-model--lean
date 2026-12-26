module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry

/-! Expand a real four-point function by fixing the first complex charge
and taking the real part. Of the eight choices for the other three signs
only the three balanced assignments survive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian MeasureTheory
open scoped ComplexConjugate

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {f g u v : RealTest}

private theorem product_re (a b c d : ℂ) :
    8 * (a.re * b.re * c.re * d.re) =
      (a * b * conj (c * d)).re + (a * c * conj (b * d)).re +
      (a * d * conj (b * c)).re + (a * b * c * d).re +
      (a * b * c * conj d).re + (a * b * d * conj c).re +
      (a * c * d * conj b).re + (a * conj (b * c * d)).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private noncomputable def reading (P N : List RealTest) (ω : Field 2) : ℝ :=
  ((P.map (magnetic ω)).prod * conj (N.map (magnetic ω)).prod).re

private theorem reading_integral (hi : HasProducts μ) (P N : List RealTest) :
    (∫ ω, reading P N ω ∂μ.toMeasure) = (moment μ P N).re :=
  integral_re (integrable_word hi P N)

private theorem real_four (h : Input ν S z μ Δ) (hf : Window f) (hg : Window g)
    (hu : Window u) (hv : Window v) :
    8 * (∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) *
      ω (componentTest 0 u) * ω (componentTest 0 v) ∂μ.toMeasure) =
      (moment μ [f,g] [u,v]).re + (moment μ [f,u] [g,v]).re +
      (moment μ [f,v] [g,u]).re := by
  let P : Fin 8 → List RealTest :=
    ![[f,g], [f,u], [f,v], [f,g,u,v], [f,g,u], [f,g,v], [f,u,v], [f]]
  let N : Fin 8 → List RealTest := ![[u,v], [g,v], [g,u], [], [v], [u], [g], [g,u,v]]
  have hi := hasProducts_limit h.limit
  have hr (i : Fin 8) : Integrable (reading (P i) (N i)) μ.toMeasure :=
    (integrable_word hi (P i) (N i)).re
  have hp (ω : Field 2) :
      8 * (ω (componentTest 0 f) * ω (componentTest 0 g) *
        ω (componentTest 0 u) * ω (componentTest 0 v)) =
        ∑ i, reading (P i) (N i) ω := by
    have hh (t : RealTest) : (magnetic ω t).re = ω (componentTest 0 t) := by simp [magnetic]
    rw [Fin.sum_univ_eight]
    change _ = reading [f,g] [u,v] ω + reading [f,u] [g,v] ω + reading [f,v] [g,u] ω +
      reading [f,g,u,v] [] ω + reading [f,g,u] [v] ω + reading [f,g,v] [u] ω +
      reading [f,u,v] [g] ω + reading [f] [g,u,v] ω
    simpa only [reading, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, map_one, mul_assoc, hh] using
      product_re (magnetic ω f) (magnetic ω g) (magnetic ω u) (magnetic ω v)
  have hzero (i : Fin 8) (hi : 3 ≤ i.val) : moment μ (P i) (N i) = 0 := by
    apply h.moment_unbalanced
    · fin_cases i <;> simp [P, Windows, hf, hg, hu, hv]
    · fin_cases i <;> simp [N, Windows, hg, hu, hv]
    · fin_cases i <;> simp [P, N] at hi ⊢
  rw [← integral_const_mul]
  simp only [hp]
  rw [integral_finsetSum _ (fun i _ => hr i)]
  simp only [reading_integral hi, Fin.sum_univ_eight,
    hzero 3 (by decide), hzero 4 (by decide), hzero 5 (by decide),
    hzero 6 (by decide), hzero 7 (by decide), Complex.zero_re, add_zero]
  rfl

/-- All three charge splittings contribute to the connected real moment.
The dot-product normalization contributes a factor two for each pair. -/
theorem Input.cumulant_defect (h : Input ν S z μ Δ) (hf : Window f) (hg : Window g)
    (hu : Window u) (hv : Window v) :
    -8 * fourthCumulant μ (EuclideanSpace.single (0 : Fin 2) 1) ![f,g,u,v] =
      defect μ f g u v + defect μ f u g v + defect μ f v g u := by
  have hp (x y : RealTest) : (moment μ [x] [y]).re = 2 * windowPair μ 0 x y := by
    rw [moment_singleton, magnetic_pair h.free h.raw h.limit, Complex.ofReal_re]
    rfl
  have he := real_four h hf hg hu hv
  rw [defect, defect, defect, moment_re_comm μ [u] [g], moment_re_comm μ [v] [g],
    moment_re_comm μ [v] [u]]
  simp only [hp, fourthCumulant, wickSum, Fin.prod_univ_four]
  change -8 * ((∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) *
      ω (componentTest 0 u) * ω (componentTest 0 v) ∂μ.toMeasure) -
    (windowPair μ 0 f g * windowPair μ 0 u v + windowPair μ 0 f u * windowPair μ 0 g v +
      windowPair μ 0 f v * windowPair μ 0 g u)) = _
  rw [neg_mul, mul_sub, he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
