module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Rows
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Compact
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Positivity

/-! Truncation on the physical plane approximates bounded zero-record
functions by bounded functions of one compact rectangular germ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Planar.Recovery.Plane (face face_le)
open Scaling.Recovery.Plane.Arm.Exhaust (face_sites unit_memLp clip_distance)
open Recovery.Plane.Footprint.Exterior.Grid (sites sites_eq mem_sites)
open Set
open Recovery.Cell (information information_eq)
open Recovery.Plane.Footprint (planeLift)
open Opening.Exterior (observations truncate_rows)
open Recovery.Plane.Footprint.Exterior.Remote (cut)
open Recovery.Plane.Hole.Reduce (view)
open Recovery.Plane.Local (rectangle)
open Recovery.Plane.Transport (embed record pulled_le)
open Recovery.Separation.Boundary (germ)
open Recovery.Strong.Mesh (field)
open Recovery.Block.Refresh (clip clip_bound measurable_clip)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped Topology RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {t : ℕ → ℝ}

include hS hβ hu in
private theorem whole_observation {x : Lp ℝ 2 μ.toMeasure}
    (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure) :
    x ∈ observations r U (fun i => sites (a i) univ) := by
  let J := embed r.field
  let P (i : ℕ) := Recovery.Plane.Transport.record ρ (pulled_le (r.mesh i) face_le)
  let f (i : ℕ) := (P i).starProjection (J x)
  have ht : Tendsto f atTop (𝓝 (J x)) :=
    UniqueCFT.Entropy.Kosaki.GermLimit.recovery
      (Opening.germ_limit r (J := ⟨zeroRecord,zeroRecord_le⟩) (Opening.plane r hS hβ (Guard.corner Current.bounded_twist))) x hx
  refine ⟨f,‖J x‖,.of_forall fun i => (P i).norm_starProjection_apply_le _,
    .of_forall fun i => ?_,fun y => ?_⟩
  · change f i ∈ lpMeas ℝ ℝ ((information (sites (a i) univ)).comap (π i)) 2 ρ
    rw [face_sites]
    exact (P i).starProjection_apply_mem _
  · have hc : Continuous (fun z : Lp ℝ 2 ρ => ⟪J y,z⟫) := continuous_const.inner continuous_id
    have ht' := (hc.tendsto (J x)).comp (ht.mono_left hu)
    change Tendsto (fun i => ⟪J y,f i⟫) U (𝓝 ⟪J y,J x⟫) at ht'
    rw [J.inner_map_map] at ht'
    exact ht'

include hS hβ hu in
private theorem cut_rectangle (m : ℕ) {y : Lp ℝ 2 μ.toMeasure}
    (hy : y ∈ observations r U (fun i => sites (a i) (cut univ m))) :
    ∃ u v : ℂ, u.re ≤ v.re ∧ u.im ≤ v.im ∧
      y ∈ lpMeas ℝ ℝ (germ (planeLift '' rectangle u v)) 2 μ.toMeasure := by
  let d : ℝ := m
  let u : ℂ := ⟨-d,-d⟩
  let v : ℂ := ⟨d,d⟩
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hre : u.re ≤ v.re := neg_le_self hd
  have him : u.im ≤ v.im := neg_le_self hd
  refine ⟨u,v,hre,him,?_⟩
  obtain ⟨f,C,hb,hf,hw⟩ := hy
  refine Opening.rectangle_limit r hS hβ hre him (k := id)
    (e := fun _ => 0) (A := fun i => sites (a i) (cut univ m))
    (tendsto_id.mono_left hu) tendsto_const_nhds ?_ hb hf hw
  refine .of_forall fun i x hx => ?_
  rw [sites_eq] at hx
  obtain ⟨z,hz,he⟩ := hx
  have hz' : ‖z‖ ≤ d := by
    have h := hz.2
    rwa [Metric.mem_closedBall,dist_zero_right] at h
  have hfit : z ∈ rectangle u v :=
    ⟨abs_le.mp ((Complex.abs_re_le_norm _).trans hz'),
      abs_le.mp ((Complex.abs_im_le_norm _).trans hz')⟩
  exact ⟨z,hfit,by simp [he]⟩

include r hS hβ hu in
private theorem close_rectangle {x : Lp ℝ 2 μ.toMeasure}
    (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure) :
    x ∈ closure {y : Lp ℝ 2 μ.toMeasure | ∃ u v : ℂ, u.re ≤ v.re ∧ u.im ≤ v.im ∧
      y ∈ lpMeas ℝ ℝ (germ (planeLift '' rectangle u v)) 2 μ.toMeasure} :=
  truncate_rows r hS hβ hu univ
    (fun m _ hy => cut_rectangle r hS hβ hu m hy)
    (whole_observation r hS hβ hu hx)

include r hS hβ hu in
/-- Every unit observable of the zero record is close in L² to a unit
observable of one compact rectangular germ. -/
theorem compact_approximation {h : Field 2 → ℝ} (hh : Measurable[zeroRecord] h)
    (hb : ∀ φ, |h φ| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u v : ℂ) (h' : Field 2 → ℝ), u.re ≤ v.re ∧ u.im ≤ v.im ∧
      Measurable[germ (planeLift '' rectangle u v)] h' ∧
      (∀ φ, |h' φ| ≤ 1) ∧ lpNorm (h - h') 2 μ.toMeasure < ε := by
  have hLp := unit_memLp (μ := μ.toMeasure) (hh.mono zeroRecord_le le_rfl) hb
  let x := hLp.toLp h
  have hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨h,hh.stronglyMeasurable,hLp.coeFn_toLp⟩
  obtain ⟨y,⟨u,v,hre,him,hy⟩,hd⟩ :=
    Metric.mem_closure_iff.mp (close_rectangle r hS hβ hu hx) ε hε
  obtain ⟨g,hg,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hy
  let h' := Recovery.Block.Refresh.clip ∘ g
  have hgLp := (Lp.memLp y).ae_eq he
  have hbound : lpNorm (h-h') 2 μ.toMeasure ≤ lpNorm (h-g) 2 μ.toMeasure := by
    have hmono := lpNorm_mono_real (f := h-h') (hLp.sub hgLp).norm fun φ => by
      simp only [Pi.sub_apply,Real.norm_eq_abs,h',Function.comp_apply,abs_sub_comm (h φ)]
      exact clip_distance (g φ) (hb φ)
    simpa only [lpNorm_norm (hLp.sub hgLp).aestronglyMeasurable] using hmono
  refine ⟨u,v,h',hre,him,measurable_clip.comp hg.measurable,fun _ => clip_bound _,
    hbound.trans_lt ?_⟩
  rw [← toReal_eLpNorm,← eLpNorm_congr_ae ((Lp.coeFn_sub x y).trans (hLp.coeFn_toLp.sub he)),
    ← Lp.norm_def,← dist_eq_norm]
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust
end
