module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Mark
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-! A motion of the field that preserves the law and the time-zero record acts
by an isometry on the time-zero space. If it commutes with the translations
in time, it commutes with the clock and carries averaged traces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Complex Filter MeasureTheory NonGaussian Set
open Rigid.Special.Axis Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Probe
open QFTInfra.Foundation (Point)
open Recovery.Plane (Realization space vacuum vacuum_ae planeSpace project stationary)
open Recovery.Plane.Embedding (translation)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Equator.Loop.Time
open NonGaussian.Charge.Truncation (clip)
open scoped Topology InnerProductSpace

section Clock

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E}

/-- An operator that commutes with the heat commutes with the whole clock. -/
theorem clock_commute (h : Clock C Ω) (A : E →L[ℂ] E)
    (hA : ∀ s : ℝ, 0 < s → ∀ x, A (C (s*I) x) = C (s*I) (A x)) {z : ℂ} (hz : 0 ≤ z.im) (x : E) :
    A (C z x) = C z (A x) := by
  let f (z : ℂ) := A (C z x) - C z (A x)
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im} :=
    (A.differentiable.comp_differentiableOn (h.orbit x)).sub (h.orbit (A x))
  obtain ⟨e,hpos,hlim⟩ : ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) :=
    ⟨fun n => 1/((n:ℝ)+1),fun n => by positivity,tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have him (z : ℂ) (n : ℕ) : (z + (e n : ℂ)*I).im = z.im + e n := by simp
  have hray (z : ℂ) : Tendsto (fun n : ℕ => z + (e n : ℂ)*I) atTop (𝓝 z) := by
    simpa using (((Complex.continuous_ofReal.tendsto 0).comp hlim).mul_const I).const_add z
  have hs (n : ℕ) : f (I + (e n : ℂ)*I) = 0 := by
    have hh := hA (1+e n) (by linarith only [hpos n]) x
    rw [show ((1+e n : ℝ) : ℂ)*I = I + (e n : ℂ)*I by push_cast; ring] at hh
    exact sub_eq_zero.mpr hh
  have hu : Tendsto (fun n : ℕ => I + (e n : ℂ)*I) atTop (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hray I,.of_forall fun n hn => ?_⟩
    have hi := (him I n).symm.trans (congrArg Complex.im hn)
    linarith only [hi,hpos n]
  have h0 : EqOn f 0 {z : ℂ | 0 < z.im} :=
    (hd.analyticOnNhd ho).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected (show 0 < I.im by simp)
      (hu.frequently (.of_forall hs))
  have hc : ContinuousOn f {z : ℂ | 0 ≤ z.im} :=
    (A.continuous.comp_continuousOn (h.strong x)).sub (h.strong (A x))
  have hp : Tendsto (fun n : ℕ => z + (e n : ℂ)*I) atTop (𝓝[{z : ℂ | 0 ≤ z.im}] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hray z,.of_forall fun n => by
      change 0 ≤ (z + (e n : ℂ)*I).im
      rw [him]
      exact add_nonneg hz (hpos n).le⟩
  have hv : Tendsto (fun n : ℕ => f (z + (e n : ℂ)*I)) atTop (𝓝 (f z)) := (hc z hz).tendsto.comp hp
  have he : f z = 0 := tendsto_nhds_unique hv (tendsto_const_nhds.congr fun n => (h0 (by
    change 0 < (z + (e n : ℂ)*I).im
    rw [him]
    exact add_pos_of_nonneg_of_pos hz (hpos n))).symm)
  exact sub_eq_zero.mp he

end Clock

/-- A motion of the field that preserves the law and the time-zero record. -/
structure Keeps (Q : FieldLaw 2) (g : Field 2 ≃ᵐ Field 2) : Prop where
  preserving : MeasurePreserving g Q.toMeasure Q.toMeasure
  forward : @Measurable _ _ zeroRecord zeroRecord g
  back : @Measurable _ _ zeroRecord zeroRecord g.symm

namespace Keeps

variable {Q : FieldLaw 2} {g : Field 2 ≃ᵐ Field 2} (h : Keeps Q g)

include h in
theorem symm : Keeps Q g.symm := ⟨h.preserving.symm g,h.back,h.forward⟩

def lift : Lp ℂ 2 Q.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 Q.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ g h.preserving

theorem lift_ae (x : Lp ℂ 2 Q.toMeasure) : ⇑(h.lift x) =ᵐ[Q.toMeasure] x ∘ g :=
  Lp.coeFn_compMeasurePreserving x h.preserving

theorem lift_symm (x : Lp ℂ 2 Q.toMeasure) : h.lift (h.symm.lift x) = x := by
  apply Lp.ext
  filter_upwards [h.lift_ae (h.symm.lift x),
    h.preserving.quasiMeasurePreserving.ae_eq_comp (h.symm.lift_ae x)] with w h₁ h₂
  rw [h₁,h₂,Function.comp_apply,Function.comp_apply,g.symm_apply_apply]

theorem lift_mem {x : Lp ℂ 2 Q.toMeasure} (hx : x ∈ planeSpace Q) : h.lift x ∈ planeSpace Q := by
  obtain ⟨f,hf,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨f ∘ g,hf.comp_measurable h.forward,
    (h.lift_ae x).trans (h.preserving.quasiMeasurePreserving.ae_eq_comp he)⟩

/-- The action on the time-zero space. -/
def act : space Q →ₗᵢ[ℂ] space Q where
  toLinearMap := (h.lift.toLinearMap.comp (planeSpace Q).subtype).codRestrict (planeSpace Q)
    fun x => h.lift_mem x.property
  norm_map' x := h.lift.norm_map x.val

theorem act_val (x : space Q) : (h.act x).val = h.lift x.val := rfl

theorem act_symm (x : space Q) : h.act (h.symm.act x) = x := Subtype.ext (h.lift_symm x.val)

theorem act_vacuum : h.act (vacuum Q) = vacuum Q := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h.lift_ae (vacuum Q).val,h.preserving.quasiMeasurePreserving.ae_eq_comp (vacuum_ae Q),
    vacuum_ae Q] with w h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

theorem act_project (w : Lp ℂ 2 Q.toMeasure) : h.act (project Q w) = project Q (h.lift w) := by
  refine ext_inner_left ℂ fun v => ?_
  have hp (v : space Q) (w : Lp ℂ 2 Q.toMeasure) : ⟪v,project Q w⟫_ℂ = ⟪v.val,w⟫_ℂ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v w
  rw [hp]
  conv_lhs => rw [← h.act_symm v]
  conv_rhs => rw [← h.lift_symm v.val]
  rw [LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,hp]
  rfl

theorem act_op {M : MomentFamily 2} {hm : RepresentsMoments Q M} {b d : Mark hm}
    (hd : d.read = b.read ∘ g) {c : ℝ} (hc : 0 < c) (x : space Q) :
    h.act (b.op hc x) = d.op hc (h.act x) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h.lift_ae (b.op hc x).val,
    h.preserving.quasiMeasurePreserving.ae_eq_comp ((trim Q b.measurable hc).multiplier_apply x),
    (trim Q d.measurable hc).multiplier_apply (h.act x),h.lift_ae x.val] with w h₁ h₂ h₃ h₄
  refine h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm))
  rw [h.act_val,h₄,Function.comp_apply,Function.comp_apply]
  change ((clip c (b.read (g w)) : ℝ) : ℂ) * _ = ((clip c (d.read w) : ℝ) : ℂ) * _
  rw [hd]
  rfl

theorem act_pulse {M : MomentFamily 2} {hm : RepresentsMoments Q M} {b d : Mark hm}
    {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q))
    (hC : ∀ s : ℝ, 0 < s → ∀ x, h.act (C (s*I) x) = C (s*I) (h.act x))
    (hd : d.read = b.read ∘ g) (ht : d.temporal = b.temporal) {c : ℝ} (hc : 0 < c) (x : space Q) :
    h.act (b.pulse H hc x) = d.pulse H hc (h.act x) := by
  have hk {z : ℂ} (hz : 0 ≤ z.im) (x : space Q) : h.act (C z x) = C z (h.act x) :=
    clock_commute H h.act.toContinuousLinearMap hC hz x
  rw [Mark.pulse,Mark.pulse,average_apply,average_apply]
  refine (ContinuousLinearMap.integral_comp_comm h.act.toContinuousLinearMap
    (average_integrable H b.temporal_smooth.continuous b.temporal_compact (b.op hc) x)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun t => ?_)
  change h.act (b.temporal t • C t (b.op hc (C (-t) x))) =
    d.temporal t • C t (d.op hc (C (-t) (h.act x)))
  rw [ht,← hk (z := -(t:ℂ)) (by simp),← h.act_op hd,← hk (z := (t:ℂ)) (by simp)]
  exact (h.act.toLinearMap.restrictScalars ℝ).map_smul _ _

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing}

/-- A motion that commutes with translations commutes with the heat. -/
theorem act_heat (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q)) {v : Point 2}
    (hc : ∀ w, g (Selection.Letter.Packet.Field.Annulus.move v w) =
      Selection.Letter.Packet.Field.Annulus.move v (g w)) (x : space Q) :
    h.act (translation hν hS ha hl v x) = translation hν hS ha hl v (h.act x) := by
  refine (h.act_project _).trans (congrArg (project Q) ?_)
  let hv := stationary hν hS ha hl v
  apply Lp.ext
  filter_upwards [h.lift_ae (Lp.compMeasurePreservingₗᵢ ℂ _ hv x.val),
    h.preserving.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving x.val hv),
    Lp.coeFn_compMeasurePreserving (h.lift x.val) hv,
    hv.quasiMeasurePreserving.ae_eq_comp (h.lift_ae x.val)] with w h₁ h₂ h₃ h₄
  refine h₁.trans (h₂.trans (Eq.trans ?_ (h₃.trans h₄).symm))
  exact congrArg x.val (hc w).symm

end Keeps
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
