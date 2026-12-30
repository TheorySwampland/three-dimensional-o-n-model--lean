module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Mesh
import Mathlib.Tactic.Linarith

/-! Centering the retained readout costs at most twice the mean error
from the uncentered position derivative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height
open Chain (MeanAbs)
open Chain.Detector (joint)
open Response.Probe (Sample Bounds)
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Ward.Detector (position position_eq)
open Equator.Trace.Source.Local

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {T : Grid.Table I} {h a B w L K E D R F : ℝ} {b : Spacing}
    {A : Stokes.Potential} {U : Set (Point 2)} {e : Fin 0 ↪ I × Fin 2} {N : ℕ}

private theorem centered_pair {Y Z : Sample I → ℝ} (hx : WallTest r X)
    (hi : Integrable Y (joint ν I).toMeasure) (hy : ∫ p, Y p ∂(joint ν I).toMeasure = 0)
    (he : MeanAbs (joint ν I).toMeasure (fun p => Y p - Z p) E) :
    |∫ p, Z p * (X p.1 - ∫ σ, X σ ∂ν.toMeasure) ∂(joint ν I).toMeasure| ≤
      |∫ p, Y p * X p.1 ∂(joint ν I).toMeasure| + 2*E := by
  let μ := (joint ν I).toMeasure
  let m := ∫ σ, X σ ∂ν.toMeasure
  have hm : |m| ≤ 1 := (show Gap.Report.Test X 1 from ⟨hx.measurable,hx.unit⟩).mean _
  have hX : Integrable (fun p => Y p * X p.1) μ :=
    hi.mul_bdd (hx.measurable.comp measurable_fst).aestronglyMeasurable (c := 1)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hx.unit _)
  have hu (p : Sample I) : |X p.1 - m| ≤ 2 := (abs_sub _ _).trans (by linarith only [hm,hx.unit p.1])
  let W (p : Sample I) := (Y p - Z p) * (X p.1 - m)
  have hw : Integrable W μ := he.integrable.mul_bdd
    ((hx.measurable.comp measurable_fst).sub_const m).aestronglyMeasurable (c := 2)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hu p)
  have hb : |∫ p, W p ∂μ| ≤ 2*E := by
    refine abs_integral_le_integral_abs.trans
      ((integral_mono hw.abs (he.integrable.abs.const_mul 2) fun p => ?_).trans ?_)
    · change |(Y p - Z p) * (X p.1 - m)| ≤ 2 * |Y p - Z p|
      rw [abs_mul,mul_comm 2]
      exact mul_le_mul_of_nonneg_left (hu p) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left he.bound zero_le_two
  have h (p : Sample I) : Z p * (X p.1-m) = (Y p * X p.1 - Y p * m) - W p := by
    unfold W
    ring
  change |∫ p, Z p * (X p.1 - m) ∂μ| ≤ _
  simp only [h]
  have hj : Integrable (fun p => Y p * X p.1 - Y p * m) μ := hX.sub (hi.mul_const m)
  change (∫ p, Y p ∂μ) = 0 at hy
  rw [integral_sub hj hw,integral_sub hX (hi.mul_const m),
    integral_mul_const,hy,zero_mul,sub_zero]
  exact (abs_sub _ _).trans (add_le_add le_rfl hb)

/-- The sum of centered local readouts against a wall test. -/
theorem read_bound (hν : IsFreeBoundaryState betaChi ν)
    (ht : Rigid.Design T ν b U e h a B 0 D R w E (Report.motionPrice a B 0 0 N))
    (hx : WallTest r X) (hc : Continuous X) (hL : 0 < L) (hF : 0 ≤ F) (hK : 0 < K)
    (hA : ∀ i j k, k ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ k (A i j) x‖ ≤ K)
    (hm : ∀ i, T.pos i ∉ U → Stokes.motion A (T.pos i) = 0)
    (hh : ∀ i j, T.pos i ∉ U → T.pos j ∉ U → Stokes.cutLine A (T.pos i) (T.pos j) = 0)
    (he : ∀ i, T.pos i ∈ U →
      Endpoint.tv ν T.signal (Response.Support.inner b (T.pos i) w) (cubeWall r) ≤ F)
    (P : Report.Plan T (Stokes.motion A) (Stokes.cutLine A) w) (hp : ∀ i, Rigid.Paid ν b h E (P i)) :
    |∑ i, (P i).value ν X| ≤
      216 * K * D * h⁻¹ * (L*F + 4*B/L) +
      2 * (Rigid.amplitude a B 0 K R D h *
        (Real.sqrt (Real.sqrt E) + Real.exp (-((N:ℝ)^2) / 4))) := by
  have hg : 0 ≤ Report.motionPrice a B 0 0 N := by unfold Report.motionPrice; positivity
  obtain ⟨hl,hk⟩ := Rigid.stokes_bound ht.radius hK hA
  obtain ⟨j,k,E₀,hr,hb⟩ := ht.totalPrice hg (by positivity : 0 ≤ 18*K)
    (by positivity : 0 ≤ 6*K) (Stokes.cutLine_swap A) hm hh hl (fun _ _ => hk _ _) P hp
  have hu := Report.position_bound P ht.bounds ht.spacing ht.rate ht.envelope
    (Stokes.cutLine_swap A) e 0 j k hr
  simp only [Report.mark,Finset.univ_eq_empty,Finset.prod_empty,sub_zero,mul_one] at hu
  obtain ⟨hi,hz⟩ := position_eq (Report.finite ht.bounds ht.spacing ht.rate ht.envelope) (Stokes.motion A) e 0
  rw [Finset.univ_eq_empty,Finset.sum_empty] at hz
  have hmain := centered_pair hx hi hz hu
  have heq : (∫ p, Report.kept ν P p * (X p.1 - ∫ σ, X σ ∂ν.toMeasure) ∂(joint ν I).toMeasure) =
      ∑ i, (P i).value ν X := by
    let Y (p : Sample I) := X p.1 - ∫ σ, X σ ∂ν.toMeasure
    have hx₂ : MemLp X 2 ν.toMeasure := hc.memLp_of_hasCompactSupport (.of_compactSpace _)
    have hy : MemLp Y 2 (joint ν I).toMeasure :=
      (hx₂.comp_measurePreserving measurePreserving_fst).sub (memLp_const _)
    have hm (i) : Integrable (fun p => (P i).read ν p * Y p) (joint ν I).toMeasure :=
      ((P i).two (ht.bounds.reroot _) ht.spacing ht.rate ht.envelope).integrable_mul hy
    simp only [Report.kept,Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => hm i)]
    exact Finset.sum_congr rfl fun i _ => (P i).value_eq (ht.bounds.reroot _) ht.spacing ht.rate ht.envelope hc
  rw [heq] at hmain
  refine hmain.trans (add_le_add
    (position_bound hν ht.bounds ht.inside ht.spacing ht.small ht.rate ht.envelope ht.short
      hx hL hF hK hA hm he ((Grid.card_le_dimension I).trans ht.dimension) e)
    (mul_le_mul_of_nonneg_left (hb.trans ?_) zero_le_two))
  have h₀ : |(0:ℝ)| ≤ Rigid.centerCost a B 0 := by simp [Rigid.centerCost]
  exact Rigid.budget_le ht.spacing ht.small ht.size ht.radius hK.le h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
