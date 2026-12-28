module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairRotation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! A two-point distribution known on compact tests of zero integrated
diagonal trace has at most one free coefficient. The variance of any
nonzero real Schwartz probe fixes that coefficient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate

open Critical MeasureTheory QFTInfra.Foundation
open Critical.Rotation (productTest productTest_apply moment_product)

private noncomputable def traceIntegral : Test 2 2 →L[ℂ] ℂ :=
  let d : Point 2 →ₗ[ℝ] Config 2 2 := LinearMap.pi fun _ => LinearMap.id
  have hd : Function.Injective d := fun _ _ h => congrFun h 0
  (SchwartzMap.integralCLM ℂ (volume : Measure (Point 2))).comp
    (SchwartzMap.compCLMOfAntilipschitz ℂ d.toContinuousLinearMap.hasTemperateGrowth
      (d.injective_iff_antilipschitz.mp hd).choose_spec.2)

private theorem traceIntegral_apply (f : Test 2 2) :
    traceIntegral f = ∫ x, pairTrace f x := rfl

private theorem trace_product_ne {p : RealTest} (hp : p ≠ 0) :
    traceIntegral (productTest fun _ : Fin 2 => p) ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x, p x ≠ 0 := by
    by_contra! h
    exact hp (SchwartzMap.ext h)
  have hi : Integrable (fun y => p y ^ 2) := by
    simp only [sq]
    exact (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) p p).integrable
  have hpos : 0 < ∫ y, p y ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero (x := x) (p.continuous.pow 2) hi
      (fun _ => sq_nonneg _) (pow_ne_zero _ hx)
  simpa only [traceIntegral_apply, pairTrace, productTest_apply, Fin.prod_const,
    integral_complex_ofReal, ne_eq, Complex.ofReal_eq_zero] using hpos.ne'

private theorem trace_identity (D : Test 2 2 →L[ℂ] ℂ)
    (he : ∀ f : Test 2 2, HasCompactSupport ⇑f → (∫ x, pairTrace f x) = 0 → D f = 0)
    (u v : Test 2 2) : traceIntegral v * D u = traceIntegral u * D v := by
  let S := {f : Test 2 2 | HasCompactSupport ⇑f}
  have hd : Dense S := SchwartzMap.dense_hasCompactSupport
  have hc : IsClosed {z : Test 2 2 × Test 2 2 |
      traceIntegral z.2 * D z.1 = traceIntegral z.1 * D z.2} :=
    isClosed_eq ((traceIntegral.continuous.comp continuous_snd).mul (D.continuous.comp continuous_fst))
      ((traceIntegral.continuous.comp continuous_fst).mul (D.continuous.comp continuous_snd))
  refine (hc.closure_subset_iff (s := S ×ˢ S)).mpr ?_ ((hd.prod hd) (u,v))
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  have hs : HasCompactSupport ⇑(traceIntegral b • a - traceIntegral a • b) :=
    (HasCompactSupport.smul_left (f := fun _ => traceIntegral b) ha).sub
      (HasCompactSupport.smul_left (f := fun _ => traceIntegral a) hb)
  have hz : traceIntegral (traceIntegral b • a - traceIntegral a • b) = 0 := by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have h := he _ hs hz
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h
  exact h

theorem pair_eq {μ η : FieldLaw 2} {M N : MomentFamily 2} {p : RealTest}
    (hm : RepresentsMoments μ M) (hn : RepresentsMoments η N) (hp : p ≠ 0)
    (hm₁ : (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1)
    (hn₁ : (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂η.toMeasure) = 1)
    (he : ∀ f : Test 2 2, HasCompactSupport ⇑f → (∫ x, pairTrace f x) = 0 →
      M 2 (fun _ => 0) f = N 2 (fun _ => 0) f)
    (f : Test 2 2) : M 2 (fun _ => 0) f = N 2 (fun _ => 0) f := by
  let D := M 2 (fun _ => 0) - N 2 (fun _ => 0)
  let g := productTest fun _ : Fin 2 => p
  have hg : D g = 0 := by
    simp only [D, g, sub_apply, moment_product hm, moment_product hn,
      mixedMoment, Fin.prod_const, hm₁, hn₁, sub_self]
  have h := trace_identity D (fun u hu hz => sub_eq_zero.mpr (he u hu hz)) f g
  rw [hg, mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (trace_product_ne hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate
