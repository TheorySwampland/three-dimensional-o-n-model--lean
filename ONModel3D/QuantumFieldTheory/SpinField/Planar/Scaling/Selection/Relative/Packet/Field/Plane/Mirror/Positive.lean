module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Positive.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Vector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reflection.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Truncation
import Mathlib.Tactic.Linarith

/-! Positivity at the half-integer plane. Translate compact windows
to the origin before passing to the lattice limit. Truncate only the
readout and then take the closure in the physical magnetic space. -/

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
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open Uniqueness.Rank.Radial.Wall
open scoped RealInnerProductSpace

private def offsetPlane : Point 2 := Pi.single 0 (-(1/2 : ℝ))

private theorem offset_zero : offsetPlane 0 = -(1/2:ℝ) := by simp [offsetPlane]

private theorem offset_mirror (f : RealTest) :
    shiftProbe offsetPlane (Collision.Mirror.reflect (1/2) f) =
      Collision.Mirror.reflect 0 (shiftProbe offsetPlane f) := by
  have ht := Collision.Mirror.reflect_shift (1/2) offsetPlane f
  rw [offset_zero,add_neg_cancel] at ht
  exact ht.symm

private theorem offset_ahead {R : Row} (hr : Supported above R) (i : R.index) :
    Reflection.Ahead (shiftProbe offsetPlane (R.test i)) := by
  refine ⟨(hr.1 i).comp_homeomorph (Homeomorph.subRight offsetPlane),fun x hx => ?_⟩
  rw [shiftProbe_apply] at hx
  have hp : 1/2 < (x-offsetPlane) 0 := hr.2 i (subset_tsupport _ hx)
  rw [Pi.sub_apply,offset_zero] at hp
  linarith only [hp]

private theorem bounded_positive (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {R : Row} (hr : Supported above R)
    {F : (R.index → ℝ) → ℝ} (hc : Continuous F) (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C) :
    0 ≤ ∫ ω, observe R.color R.test F ω * observe R.color R.test F (mirrorField ω)
      ∂(normalizedLaw Q).toMeasure := by
  obtain ⟨a,z,_,ht⟩ := (source s hν hS hp hQ).1
  rw [← Annulus.move_integral s.normalized offsetPlane (fun ω =>
    observe R.color R.test F ω * observe R.color R.test F (mirrorField ω))]
  have hh := Reflection.limit_nonneg hν hS ht R.color (offset_ahead hr) hc hb
  refine hh.trans_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only [observe,Function.comp_apply,mirror_component,← offset_mirror]
  rfl

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} (v : Model Q Δ m A)

private theorem row_positive (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {R : Row} (hr : Supported above R) {Y : Radial.Ambient Q}
    (hy : RealizesRow R Y) :
    0 ≤ ⟪Y,(Lp.compMeasurePreservingₗᵢ ℝ mirrorField (mirror_preserving v)) Y⟫ := by
  let Z := Lp.compMeasurePreservingₗᵢ ℝ mirrorField (mirror_preserving v) Y
  let g := R.apply ∘ mirrorField
  have hg : Continuous g := by
    have he : g = observe R.color (Collision.Mirror.reflect (1/2) ∘ R.test) R.rule := by
      funext ω
      simp only [g,Function.comp_apply,Row.apply,observe,mirror_component]
    rw [he]
    exact Reflection.continuous_observe _ _ R.continuous
  have hy' : ⇑Y =ᵐ[(normalizedLaw Q).toMeasure] R.apply := hy
  have hz : ⇑Z =ᵐ[(normalizedLaw Q).toMeasure] g :=
    (Lp.coeFn_compMeasurePreserving _ (mirror_preserving v)).trans
      ((mirror_preserving v).quasiMeasurePreserving.ae_eq_comp hy')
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
  exact ge_of_tendsto' ht fun n => bounded_positive v.system hν hS hp hQ hr
    ((continuous_trim n).comp R.continuous) ⟨n,fun _ => trim_le _ _⟩

theorem mirror_positive (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {X : Radial.Ambient Q} (hx : AEStronglyMeasurable[info above] X (normalizedLaw Q).toMeasure) :
    0 ≤ ⟪X,(Lp.compMeasurePreservingₗᵢ ℝ mirrorField (mirror_preserving v)) X⟫ := by
  let P : Radial.Ambient Q →ₗᵢ[ℝ] Radial.Ambient Q :=
    Lp.compMeasurePreservingₗᵢ ℝ mirrorField (mirror_preserving v)
  let B := {Y : Radial.Ambient Q | 0 ≤ ⟪Y,P Y⟫}
  have hc : IsClosed B := isClosed_le continuous_const (continuous_id.inner P.continuous)
  suffices X ∈ closure B from hc.closure_eq.le this
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨R,Y,hr,hy,hd⟩ := approximate_row hx he
  exact ⟨Y,row_positive v hν hS hp hQ hr hy,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
