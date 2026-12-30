module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Stokes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Speed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Speed

/-! Sum the single-score wall estimate for the motion of a full table.
The cost of normalizing its velocity is one inverse mesh spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height
open Chain (cost)
open Chain.Detector (joint)
open Response.Probe (Sample Bounds normal unitOne)
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Ward.Detector (factor position)
open Equator.Trace.Source.Local (Report.finite)

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {T : Grid.Table I} {h a B w L K E : ℝ} {b : Spacing}
    {A : Stokes.Potential} {U : Set (Point 2)}

omit [Fintype I] in
theorem factor_bound (hK : 0 < K)
    (hA : ∀ i j k, k ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ k (A i j) x‖ ≤ K)
    (i : I) (j : Chain.Label) : |factor T (Stokes.motion A) i j| ≤ 36*K := by
  let v := Response.Flux.field (Stokes.velocity A)
  let x := T.pos i
  have hv : ‖v x‖ ≤ 6*K := by
    simpa only [norm_iteratedFDeriv_zero] using
      Stokes.field_bound (n := 0) A x (fun i j => hA i j _ (by decide) x)
  have hw : ‖Response.Flux.angular (fderiv ℝ v x)‖ ≤ 6*K := by
    refine (Response.Flux.angular_norm _).trans ?_
    rw [← norm_iteratedFDeriv_one]
    exact Stokes.field_bound A x (fun i j => hA i j _ (by decide) x)
  rw [factor,Chain.Variation.local_value,Chain.value]
  have h₁ : ‖(Chain.Variation.locate x (Stokes.motion A x)).1‖ ≤ 6*K := by
    change ‖Chain.velocity (Response.Flux.jet v (fderiv ℝ v) x) x‖ ≤ _
    rw [Response.Flux.velocity_jet,sub_self]
    simpa only [map_zero,LinearMap.zero_apply,add_zero] using hv
  have h₂ : ‖(Chain.Variation.locate x (Stokes.motion A x)).2‖ ≤ 6*K := hw
  refine (abs_add_le _ _).trans ((add_le_add (Chain.dot_bound _ _) (Chain.dot_bound _ _)).trans ?_)
  calc
    _ ≤ 3 * (6*K) * 1 + 3 * (6*K) * 1 := by
      gcongr <;> first | exact (Chain.probe_bound j).1 | exact (Chain.probe_bound j).2
    _ = _ := by ring

/-- One physical score in the velocity units of the table. -/
theorem physical_pair (hν : IsFreeBoundaryState betaChi ν)
    (ht : Bounds ν h a B T) (hs : Response.Support.Inside T b h)
    (hh : 0 < h) (hh' : h ≤ 1) (ha : 0 < a) (hB : 1 ≤ B) (hw : 8*h ≤ w)
    (hx : WallTest r X) (hL : 0 < L) (i : I) (j : Chain.Label)
    (he : Endpoint.tv ν T.signal (Response.Support.inner b (T.pos i) w) (cubeWall r) ≤ E) :
    |∫ p, sampledScore ν T.signal T.velocity i j p * X p.1 ∂(joint ν I).toMeasure| ≤
      h⁻¹ * (L*E + 4*B/L) := by
  have hloc := hs.normal.near (i := i) hw
    (show ‖T.pos i - T.pos i‖ ≤ w by rw [sub_self,norm_zero]; linarith) j
  have hp := paired hν ha hB ht.signal ht.velocity hloc hx hL
  have hk := Chain.Table.speedSq_bound ht.velocity i j
  have hcost : h ≤ cost h j := by unfold cost; split <;> first | exact hh' | exact le_rfl
  have h₀ : 0 < cost h j := hh.trans_le hcost
  have heq : (∫ p, sampledScore ν T.signal (normal T h).velocity i j p * X p.1
      ∂ν.toMeasure.prod (Grid.noise I)) =
      cost h j * ∫ p, sampledScore ν T.signal T.velocity i j p * X p.1 ∂(joint ν I).toMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    exact (congrArg (· * X p.1) (Response.Probe.normal_one ν T h i j p)).trans (mul_assoc _ _ _)
  rw [heq,abs_mul,abs_of_pos h₀] at hp
  rw [← div_eq_inv_mul,le_div_iff₀ hh,mul_comm]
  refine (mul_le_mul_of_nonneg_right hcost (abs_nonneg _)).trans (hp.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left he hL.le)
    (div_le_div_of_nonneg_right (by linarith only [hk]) hL.le)

/-- The sum of the position derivatives is small against every wall test. -/
theorem position_bound (hν : IsFreeBoundaryState betaChi ν)
    (ht : Bounds ν h a B T) (hs : Response.Support.Inside T b h)
    (hh : 0 < h) (hh' : h ≤ 1) (ha : 0 < a) (hB : 1 ≤ B) (hw : 8*h ≤ w)
    (hx : WallTest r X) (hL : 0 < L) (hE : 0 ≤ E) (hK : 0 < K)
    (hA : ∀ i j k, k ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ k (A i j) x‖ ≤ K)
    (hm : ∀ i, T.pos i ∉ U → Stokes.motion A (T.pos i) = 0)
    (he : ∀ i, T.pos i ∈ U →
      Endpoint.tv ν T.signal (Response.Support.inner b (T.pos i) w) (cubeWall r) ≤ E)
    {D : ℝ} (hD : (Fintype.card I:ℝ) ≤ D) (e : Fin 0 ↪ I × Fin 2) :
    |∫ p, position T (Stokes.motion A) ν e 0 p * X p.1 ∂(joint ν I).toMeasure| ≤
      216 * K * D * h⁻¹ * (L*E + 4*B/L) := by
  let F (i : I) (j : Chain.Label) (p : Sample I) := sampledScore ν T.signal T.velocity i j p * X p.1
  let c := factor T (Stokes.motion A)
  let J := (joint ν I).toMeasure
  have ht' := Report.finite ht hh ha hB
  have hi (i j) : Integrable (F i j) J :=
    (sampledScore_zero (fun u => (ht'.signal u).measurable)
      (fun i j k => (ht'.velocity i j k).measurable) (fun k => (ht'.velocity i j k).integrable)).1.mul_bdd
      (hx.measurable.comp measurable_fst).aestronglyMeasurable (c := 1)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hx.unit _)
  have heq : (fun p => position T (Stokes.motion A) ν e 0 p * X p.1) =
      fun p => ∑ i, ∑ j, c i j * F i j p := by
    funext p
    simp only [position,Chain.Table.positionSum,Chain.Table.read,Finset.prod_empty,
      Finset.univ_eq_empty,sub_zero,mul_one,Finset.sum_mul,mul_assoc]
    rfl
  rw [heq,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => (hi i j).const_mul (c i j)))]
  have hB' := zero_le_one.trans hB
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, ∑ _j : Chain.Label, 36*K * (h⁻¹ * (L*E + 4*B/L)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => (hi i j).const_mul (c i j))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [integral_const_mul,abs_mul]
      by_cases hu : T.pos i ∈ U
      · exact mul_le_mul (factor_bound hK hA i j)
          (physical_pair hν ht hs hh hh' ha hB hw hx hL i j (he i hu)) (abs_nonneg _) (by positivity)
      · have hzero : c i j = 0 := by simp [c,factor,hm i hu,Chain.value]
        rw [hzero,abs_zero,zero_mul]
        positivity
    _ = 216 * K * Fintype.card I * h⁻¹ * (L*E + 4*B/L) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Chain.Label,Fintype.card_prod,Fintype.card_fin]
      push_cast
      ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
