module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Vector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reflection.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Truncation
import Mathlib.Tactic.Linarith

/-! Separate the positive and negative records by the true plane.
The fixed row inequality passes to a closed cone in the full
field space by truncation and cylindrical density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Filter
open Equator.Rigid (normalizedLaw)
open MeasureTheory NonGaussian
open scoped Topology

variable {Q : FieldLaw 2} {Δ : ℝ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open QFTInfra.Foundation (Point)
open Planar.Recovery.Strong.Magnetic (info)
open Planar.Recovery.Layer.Match.Sphere
open Stress.Fixed.Construction.WallGate.Thin.Law
  (trim continuous_trim trim_le trim_le_abs trim_eventually)
open Uniqueness.Rank.Radial.Wall
open scoped RealInnerProductSpace

private theorem zero_bounded_positive (s : Radial.System Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {R : Row} (hr : Supported (Projection.upper normal 0) R)
    {F : (R.index → ℝ) → ℝ} (hc : Continuous F) (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C) :
    0 ≤ ∫ ω, observe R.color R.test F ω * observe R.color R.test F (zeroMirror ω)
      ∂(normalizedLaw Q).toMeasure := by
  obtain ⟨a,z,_,ht⟩ := (source s hν hS hp hQ).1
  have ha (i : R.index) : Reflection.Ahead (R.test i) :=
    ⟨hr.1 i,fun _ hx => hr.2 i (subset_tsupport _ hx)⟩
  have hh := Reflection.limit_nonneg hν hS ht R.color ha hc hb
  refine hh.trans_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only [observe,Function.comp_apply,zeroMirror_component]

private theorem zero_row_positive (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {R : Row}
    (hr : Supported (Projection.upper normal 0) R) {Y : Radial.Ambient Q}
    (hy : RealizesRow R Y) :
    0 ≤ ⟪Y,(Lp.compMeasurePreservingₗᵢ ℝ zeroMirror (zeroMirror_preserving s hν hS hQ)) Y⟫ := by
  let Z := Lp.compMeasurePreservingₗᵢ ℝ zeroMirror (zeroMirror_preserving s hν hS hQ) Y
  let g := R.apply ∘ zeroMirror
  have hg : Continuous g := by
    have he : g = observe R.color (Collision.Mirror.reflect 0 ∘ R.test) R.rule := by
      funext ω
      simp only [g,Function.comp_apply,Row.apply,observe,zeroMirror_component]
    rw [he]
    exact Reflection.continuous_observe _ _ R.continuous
  have hy' : ⇑Y =ᵐ[(normalizedLaw Q).toMeasure] R.apply := hy
  have hz : ⇑Z =ᵐ[(normalizedLaw Q).toMeasure] g :=
    (Lp.coeFn_compMeasurePreserving _ (zeroMirror_preserving s hν hS hQ)).trans
      ((zeroMirror_preserving s hν hS hQ).quasiMeasurePreserving.ae_eq_comp hy')
  have he : (fun ω => ⟪Y ω,Z ω⟫) =ᵐ[(normalizedLaw Q).toMeasure]
      (fun ω => R.apply ω * g ω) := by
    filter_upwards [hy',hz] with ω ha hb
    rw [Real.inner_apply,ha,hb,mul_comm]
  have hi := (L2.integrable_inner Y Z).congr he
  have ht : Tendsto (fun n => ∫ ω, trim n (R.apply ω) * trim n (g ω) ∂(normalizedLaw Q).toMeasure)
      atTop (𝓝 ⟪Y,Z⟫) := by
    rw [L2.inner_def,integral_congr_ae he]
    refine tendsto_integral_of_dominated_convergence (fun ω => |R.apply ω * g ω|)
      (fun n => (((continuous_trim n).comp R.continuous_apply).mul
        ((continuous_trim n).comp hg)).aestronglyMeasurable) hi.abs ?_ ?_
    · intro n
      filter_upwards with ω
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact mul_le_mul (trim_le_abs ..) (trim_le_abs ..) (abs_nonneg _) (abs_nonneg _)
    filter_upwards with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [trim_eventually (R.apply ω),trim_eventually (g ω)] with n hu hv
    rw [hu,hv]
  exact ge_of_tendsto' ht fun n => zero_bounded_positive s hν hS hp hQ hr
    ((continuous_trim n).comp R.continuous) ⟨n,fun _ => trim_le _ _⟩

theorem zero_positive (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {X : Radial.Ambient Q} (hx : AEStronglyMeasurable[info (Projection.upper normal 0)] X (normalizedLaw Q).toMeasure) :
    0 ≤ ⟪X,(Lp.compMeasurePreservingₗᵢ ℝ zeroMirror (zeroMirror_preserving s hν hS hQ)) X⟫ := by
  let P : Radial.Ambient Q →ₗᵢ[ℝ] Radial.Ambient Q :=
    Lp.compMeasurePreservingₗᵢ ℝ zeroMirror (zeroMirror_preserving s hν hS hQ)
  let B := {Y : Radial.Ambient Q | 0 ≤ ⟪Y,P Y⟫}
  have hc : IsClosed B := isClosed_le continuous_const (continuous_id.inner P.continuous)
  suffices X ∈ closure B from hc.closure_eq.le this
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨R,Y,hr,hy,hd⟩ := approximate_row hx he
  exact ⟨Y,zero_row_positive s hν hS hp hQ hr hy,hd⟩


theorem zeroMirror_lower :
    @Measurable (Field 2) (Field 2) (info (Projection.upper normal 0))
      (info (Projection.lower normal 0)) zeroMirror := by
  apply zeroMirror_info
  intro x hx
  change 0 < Collision.Mirror.point 0 x 0
  rw [Collision.Mirror.point_apply,ite_eq_left rfl]
  linarith only [show x 0 < 0 from hx]

theorem zeroMirror_upper :
    @Measurable (Field 2) (Field 2) (info (Projection.lower normal 0))
      (info (Projection.upper normal 0)) zeroMirror := by
  apply zeroMirror_info
  intro x hx
  change Collision.Mirror.point 0 x 0 < 0
  rw [Collision.Mirror.point_apply,ite_eq_left rfl]
  linarith only [show 0 < x 0 from hx]

theorem zero_fixed (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (F : Radial.Ambient Q) :
    Projection.pull (zeroMirror_preserving s hν hS hQ) (zeroForecast Q F) = zeroForecast Q F :=
  Projection.fixed (zero_markov s hν hS hp hQ) (zeroMirror_preserving s hν hS hQ)
    zeroMirror_twice zeroMirror_lower (fun _ => zero_positive s hν hS hp hQ) F

theorem zero_reflect (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (F : Radial.Ambient Q) :
    (zeroForecast Q F) ∘ zeroMirror =ᵐ[(normalizedLaw Q).toMeasure] zeroForecast Q F :=
  (Lp.coeFn_compMeasurePreserving _ (zeroMirror_preserving s hν hS hQ)).symm.trans
    (EventuallyEq.of_eq (congrArg (fun x : Radial.Ambient Q => (x : Field 2 → ℝ)) (zero_fixed s hν hS hp hQ F)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
