module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Field.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Integral.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann

/-! Pass the grid estimate to all pairs of magnetic windows, including
coincident windows. The same cluster can be read on integer meshes,
so it also inherits its two dimensions from further thermal recovery. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open FirstZero.Ball (integrate)
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {Q : FieldLaw 2}
    {hS : IsRawField S} {f : RealTest}

theorem Recovers.detected (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) : ∃ Δ e, Detected Q Δ e := by
  obtain ⟨n,hn,ht,hl⟩ := Equator.Law.reciprocal_cluster hν hS hf hQ
  obtain ⟨k,hk,hm⟩ := strictMono_subseq_of_tendsto_atTop ht
  have hv := vanishing_reciprocal hm (fun i => hn (k i))
  have hc := Selection.probe_limit_of_tendsto hν hS hf hv (hl.comp hk.tendsto_atTop)
  obtain ⟨Δ,e,hd,_⟩ := h.joint hν hf hm hc
  exact ⟨Δ,e,hd⟩

/-- The two-point formula at contact results from integration, without
an extra term on the diagonal. -/
theorem Recovers.represents (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    FirstZero.Heat.Represents Q (fun x y => 2 * Equator.Magnetic.kernel Q 2 ![0,0] ![x,y]) := by
  obtain ⟨n,hn,ht,hl⟩ := Equator.Law.reciprocal_cluster hν hS hf hQ
  let a (i) := reciprocal (n i) (hn i)
  let z := probeUnit ν S f
  have hv : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have ha := NonGaussian.Ratio.tendsto_atBot_of_vanishing hv
  have hs := hv.eventually_le_const one_pos
  have hw := Selection.probe_limit_of_tendsto hν hS hf hv hl
  let K := fun x y => 2 * Equator.Magnetic.kernel Q 2 ![0,0] ![x,y]
  have hk : FirstZero.Heat.Sampled ν z a K :=
    fun _ _ hx => Equator.Magnetic.grid_limit hν hS hf hv hl hx
  obtain ⟨C,_,hc⟩ := h.grid_bound hν hf
  intro p q
  let G (i : ℕ) (u : Point 2 × Point 2) :=
    grid ν z (a i) u.1 u.2 * p (rounded (a i) u.1) * q (rounded (a i) u.2)
  let F (u : Point 2 × Point 2) := K u.1 u.2 * p u.1 * q u.2
  let B (u : Point 2 × Point 2) :=
    C * ((1 + ‖u.1-u.2‖ ^ (-(2:ℝ))) * gridBound p u.1 * gridBound q u.2)
  have hi : Integrable B :=
    (integrable_envelope (p := 2) (by norm_num) (by norm_num) p q).const_mul C
  have hb : ∀ᶠ i in atTop, ∀ u : Point 2 × Point 2, u.1 ≠ u.2 → ‖G i u‖ ≤ B u := by
    filter_upwards [hs] with i hi' u hu
    have hd := hc (n i) (hn i) _ _ hu
    have hp := rounded_le p hi' u.1
    have hq := rounded_le q hi' u.2
    simp only [G,B,Real.norm_eq_abs,abs_mul,← mul_assoc]
    exact mul_le_mul (mul_le_mul hd hp (abs_nonneg _) ((abs_nonneg _).trans hd)) hq
      (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hd) ((abs_nonneg _).trans hp))
  have he : ∀ᵐ u, Tendsto (fun i => G i u) atTop (𝓝 (F u)) := by
    filter_upwards [ae_ne] with u hu
    exact ((hk _ _ hu).mul (p.continuous.continuousAt.tendsto.comp
      ((tendsto_rounded u.1).comp ha))).mul
        (q.continuous.continuousAt.tendsto.comp ((tendsto_rounded u.2).comp ha))
  have hm : ∀ᶠ i in atTop, AEStronglyMeasurable (G i) volume :=
    hs.mono fun i hi' => (integrable_pair_grid ν z p q (a i) hi').aestronglyMeasurable
  have hm' : AEStronglyMeasurable F volume := (hk.aestronglyMeasurable.mul
    (p.continuous.measurable.comp measurable_fst).aestronglyMeasurable).mul
    (q.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  refine ⟨hi.mono' hm' ?_, tendsto_nhds_unique_of_eventuallyEq
    (FirstZero.Heat.tendsto_pair hw p q)
    (tendsto_integral_filter_of_dominated_convergence B hm
      (hb.mono fun _ hi' => ae_ne.mono hi') hi he) ?_⟩
  · filter_upwards [he,ae_ne] with u hu hne
    exact le_of_tendsto hu.norm (hb.mono fun _ hi' => hi' u hne)
  · exact hs.mono fun i hi' => pair_grid hν hS z p q (a i) hi'

theorem Recovers.variance (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (p : RealTest) :
    (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂Q.toMeasure) =
      integrate (Equator.Magnetic.kernel Q 2 ![0,0]) (fun _ => p) := by
  let G := fun u : Point 2 × Point 2 =>
    2 * Equator.Magnetic.kernel Q 2 ![0,0] ![u.1,u.2] * p u.1 * p u.2
  have hv := (volume_preserving_finTwoArrow (Point 2)).integral_comp' G
  change (∫ x : Config 2 2, G (x 0, x 1)) = ∫ u, G u at hv
  have he : Collision.pair Q p p = ∫ u, G u := (h.represents hν hf hQ p p).2
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  simp only [sq]
  change Collision.pair Q p p = _
  rw [he, ← hv, integrate, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hx : (![x 0, x 1] : Config 2 2) = x := by funext i; fin_cases i <;> rfl
  simp only [G, hx, Fin.prod_univ_two]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
