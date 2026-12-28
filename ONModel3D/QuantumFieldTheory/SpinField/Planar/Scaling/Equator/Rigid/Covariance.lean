module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Four
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Integral.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import Mathlib.Tactic.Ring

/-! The actual covariance on a cluster law, including overlapping
Schwartz windows. All estimates are on one reciprocal realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open FirstZero.Ball (RealWord integrate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2} {η : ℝ}

namespace Growth

/-- This is the full dot-product covariance. The 2 is the number of
spin coordinates. -/
theorem represents (h : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    FirstZero.Heat.Represents μ (fun x y => 2 * Magnetic.kernel μ 2 ![0, 0] ![x, y]) := by
  obtain ⟨n, hn, ht, hl⟩ := Law.reciprocal_cluster hν hS hp hμ
  let a := fun j => reciprocal (n j) (hn j)
  let z := probeUnit ν S p
  let K := fun x y => 2 * Magnetic.kernel μ 2 ![0, 0] ![x, y]
  have hv : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have ha := Ratio.tendsto_atBot_of_vanishing hv
  have hs := hv.eventually_le_const one_pos
  have hw := Selection.probe_limit_of_tendsto hν hS hp hv hl
  have hk : FirstZero.Heat.Sampled ν z a K := fun _ _ hx => Magnetic.grid_limit hν hS hp hv hl hx
  obtain ⟨C, _, hc⟩ := h.grid hν hS hp hn ht hl
  intro f g
  let F := fun u : Point 2 × Point 2 => K u.1 u.2 * f u.1 * g u.2
  let G := fun j (u : Point 2 × Point 2) =>
    Collision.grid ν z (a j) u.1 u.2 * f (rounded (a j) u.1) * g (rounded (a j) u.2)
  let B := fun u : Point 2 × Point 2 =>
    C * ((1 + ‖u.1 - u.2‖ ^ (-(2 : ℝ))) * gridBound f u.1 * gridBound g u.2)
  have hB : Integrable B :=
    (integrable_envelope (p := 2) (by norm_num) (by norm_num) f g).const_mul C
  have hb : ∀ᶠ j in atTop, ∀ u : Point 2 × Point 2, u.1 ≠ u.2 → ‖G j u‖ ≤ B u := by
    filter_upwards [hc, hs] with j hj hj' u hu
    have hd := hj _ _ hu
    have hf := rounded_le f hj' u.1
    have hg := rounded_le g hj' u.2
    simp only [G, B, Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul hd hf (abs_nonneg _) ((abs_nonneg _).trans hd)) hg
      (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hd) ((abs_nonneg _).trans hf))
  have he : ∀ᵐ u, Tendsto (fun j => G j u) atTop (𝓝 (F u)) := by
    filter_upwards [ae_ne] with u hu
    exact ((hk _ _ hu).mul (f.continuous.continuousAt.tendsto.comp
      ((tendsto_rounded u.1).comp ha))).mul
        (g.continuous.continuousAt.tendsto.comp ((tendsto_rounded u.2).comp ha))
  have hm : ∀ᶠ j in atTop, AEStronglyMeasurable (G j) volume :=
    hs.mono fun j hj => (integrable_pair_grid ν z f g (a j) hj).aestronglyMeasurable
  have hi : Integrable F := by
    refine hB.mono' ((hk.aestronglyMeasurable.mul
      (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable).mul
        (g.continuous.measurable.comp measurable_snd).aestronglyMeasurable) ?_
    filter_upwards [he, ae_ne] with u hu hu'
    exact le_of_tendsto hu.norm (hb.mono fun _ hj => hj u hu')
  refine ⟨hi, tendsto_nhds_unique_of_eventuallyEq (FirstZero.Heat.tendsto_pair hw f g)
    (tendsto_integral_filter_of_dominated_convergence B hm (hb.mono fun _ hj => ae_ne.mono hj) hB he) ?_⟩
  exact hs.mono fun j hj => pair_grid hν hS z f g (a j) hj

/-- The no-contact identity in the exact form used for dilation of the
entire normalized law. The test need not have compact support. -/
theorem variance (h : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (f : RealTest) :
    (∫ ω, (ω (componentTest 0 f)) ^ 2 ∂μ.toMeasure) =
      integrate (Magnetic.kernel μ 2 ![0, 0]) (fun _ => f) := by
  let G := fun u : Point 2 × Point 2 => 2 * Magnetic.kernel μ 2 ![0, 0] ![u.1, u.2] * f u.1 * f u.2
  have hv := (volume_preserving_finTwoArrow (Point 2)).integral_comp' G
  change (∫ x : Config 2 2, G (x 0, x 1)) = ∫ u, G u at hv
  have he : pair μ f f = ∫ u, G u := (h.represents hν hS hp hμ f f).2
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  simp only [sq]
  change pair μ f f = _
  rw [he, ← hv, integrate, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hx : (![x 0, x 1] : Config 2 2) = x := by funext i; fin_cases i <;> rfl
  simp only [G, hx, Fin.prod_univ_two]
  ring

theorem scales (h : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) {Δ : ℝ}
    (hs : ∀ (k : ℕ) (l : Fin k → Fin 2) (x : Config 2 k), Function.Injective x →
      ∀ r : Spacing, Magnetic.kernel μ k l (r.val • x) =
        r.val ^ (-(k : ℝ) * Δ) * Magnetic.kernel μ k l x) :
    Scales μ Δ :=
  Law.scales_of_kernel hν hS hp hμ hs fun f _ => h.variance hν hS hp hμ f

end Growth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
