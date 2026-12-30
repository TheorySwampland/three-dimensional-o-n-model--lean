module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Conserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Smear
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A dilation carries the cut-off current at one radius to the current at the
dilated radius. The charge of a local operator is therefore rescaled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {V : Motion H} {q : ℝ}

/-- A dilation by the factor q for translations, regions and point fields of dimension three. -/
structure Dilation (g : Germ R heat (Fin 3)) (A : ℝ → VonNeumannAlgebra H) (Ω : H)
    (V : Motion H) (q : ℝ) : Prop where
  positive : 0 < q
  vacuum : V Ω = Ω
  shift : ∀ p v, V (R p v) = R (q • p) (V v)
  region : ∀ r, 0 < r → ∀ X ∈ A r, V.conjStarAlgEquiv X ∈ A (q * r)
  germ : ∀ k a, 0 < a → ∀ v, V (g.op k a a v) = q^3 • g.op k (q * a) (q * a) (V v)

namespace Dilation

variable {g : Germ R heat (Fin 3)} (d : Dilation g A Ω V q)
include d

private theorem time_eq (t : ℝ) (v : H) : V (time R t v) = time R (q * t) (V v) := by
  have h := d.shift (t,0) v
  rwa [Prod.smul_mk,smul_zero] at h

theorem moved_eq (X : H →L[ℂ] H) (t : ℝ) :
    moved (time R) (V.conjStarAlgEquiv X) t = V.conjStarAlgEquiv (moved (time R) X (q⁻¹ * t)) := by
  ext v
  obtain ⟨w,rfl⟩ := V.surjective v
  obtain ⟨u,rfl⟩ := (time R (q⁻¹ * t)).surjective w
  have hconj (T : H →L[ℂ] H) (w : H) : V.conjStarAlgEquiv T (V w) = V (T w) := by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,V.symm_apply_apply]
  have h (w : H) : V (time R (q⁻¹ * t) w) = time R t (V w) := by
    rw [d.time_eq,mul_inv_cancel_left₀ d.positive.ne']
  rw [hconj,moved_apply,h,h,moved_apply,hconj]

private def conjugation (V : Motion H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous V.conjStarAlgEquiv.toAlgEquiv.toLinearMap 1 fun A => by
    rw [one_mul]
    exact (moved_norm (U := fun _ => V) A 0).le

theorem smooth_mem {r : ℝ} (hr : 0 < r) {X : H →L[ℂ] H} (hX : X ∈ smooth (time R) (A r)) :
    V.conjStarAlgEquiv X ∈ smooth (time R) (A (q * r)) := by
  refine ⟨?_,?_⟩
  · rw [funext (d.moved_eq X)]
    exact ((conjugation V).restrictScalars ℝ).contDiff.comp (hX.1.comp (contDiff_const.mul contDiff_id))
  · have hl : Tendsto (fun t : ℝ => q⁻¹ * t) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => q⁻¹ * t := continuous_const.mul continuous_id
      simpa only [mul_zero] using h.tendsto 0
    filter_upwards [hl.eventually hX.2] with t ht
    rw [d.moved_eq]
    exact d.region r hr _ ht

theorem derive_eq {r : ℝ} {X : H →L[ℂ] H} (hX : X ∈ smooth (time R) (A r)) :
    derive (time R) (V.conjStarAlgEquiv X) = (q⁻¹ : ℂ) • V.conjStarAlgEquiv (derive (time R) X) := by
  have h₁ : HasDerivAt (fun t : ℝ => q⁻¹ * t) q⁻¹ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul q⁻¹
  have h₂ : HasDerivAt (moved (time R) X) (deriv (moved (time R) X) 0) (q⁻¹ * 0) := by
    rw [mul_zero]
    exact hasDeriv hX 0
  have h₃ := ((conjugation V).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) (h₂.scomp (0:ℝ) h₁)
  have h₄ : HasDerivAt (moved (time R) (V.conjStarAlgEquiv X))
      (conjugation V (q⁻¹ • deriv (moved (time R) X) 0)) 0 :=
    h₃.congr_of_eventuallyEq (.of_forall fun t => d.moved_eq X t)
  rw [derive,h₄.deriv,derive]
  have h₅ : (q⁻¹ : ℝ) • deriv (moved (time R) X) 0 = (q⁻¹ : ℂ) • deriv (moved (time R) X) 0 := by
    rw [← Complex.ofReal_inv]
    exact (Complex.coe_smul _ _).symm
  change (-Complex.I) • conjugation V _ = (q⁻¹ : ℂ) • conjugation V ((-Complex.I) • deriv (moved (time R) X) 0)
  rw [h₅,map_smul,map_smul,smul_comm]

private theorem window_eq {r : ℝ} (hr : 0 < r) (k : Fin 3) (p : ℝ × ℂ) :
    (window r hr k).toFun p = q * (window (q * r) (mul_pos d.positive hr) k).toFun (q • p) := by
  have hq := d.positive.ne'
  fin_cases k
  · change r⁻¹ * _ * plate (r⁻¹ • p.2) = q * ((q * r)⁻¹ * _ * plate ((q * r)⁻¹ • (q • p.2)))
    have h₁ : (q * r)⁻¹ • (q • p.2) = r⁻¹ • p.2 := by
      rw [smul_smul]
      congr 1
      field_simp
    have h₂ : (q * r)⁻¹ * (q * p.1) = r⁻¹ * p.1 := by field_simp
    change r⁻¹ * pulse.normed volume (r⁻¹ * p.1) * _ =
      q * ((q * r)⁻¹ * pulse.normed volume ((q * r)⁻¹ * (q * p.1)) * _)
    rw [h₁,h₂]
    field_simp
  · exact (mul_zero q).symm
  · exact (mul_zero q).symm

private theorem smeared_eq (hR : Shift R) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (v : H) :
    V (smeared hR (fun k => g.op k a a) (window r hr) v) =
      q • smeared hR (fun k => g.op k (q * a) (q * a)) (window (q * r) (mul_pos d.positive hr)) (V v) := by
  let F := slice R (fun k => g.op k (q * a) (q * a)) (window (q * r) (mul_pos d.positive hr)) (V v)
  have hq := d.positive
  have hdim : Module.finrank ℝ (ℝ × ℂ) = 3 := by simp
  have : (volume : Measure (ℝ × ℂ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h₁ := Measure.integral_comp_smul (volume : Measure (ℝ × ℂ)) F q
  rw [hdim,abs_of_pos (by positivity)] at h₁
  have h₂ (p : ℝ × ℂ) : V (slice R (fun k => g.op k a a) (window r hr) v p) = (q * q^3) • F (q • p) := by
    change V (∑ k, _) = (q * q^3) • ∑ k, _
    rw [map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h₃ (c : ℝ) (w : H) : V (c • w) = c • V w :=
      V.toLinearIsometry.toContinuousLinearMap.map_smul_of_tower c w
    have h₄ (c : ℝ) (p : ℝ × ℂ) (w : H) : R p (c • w) = c • R p w :=
      (R p).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower c w
    rw [h₃,d.shift,d.germ k a ha,d.shift,h₄,d.window_eq hr,smul_neg,smul_smul,smul_smul]
    congr 1
    ring
  change V.toLinearIsometry.toContinuousLinearMap (∫ p, slice R _ (window r hr) v p) = q • ∫ p, F p
  rw [← ContinuousLinearMap.integral_comp_comm _ (slice_integrable hR _ _ v)]
  refine (integral_congr_ae (.of_forall h₂)).trans ?_
  rw [integral_smul,h₁,smul_smul]
  congr 1
  field_simp

variable (hR : Shift R) (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))
    (hc : Clock (time R) heat)

theorem orbit_mem {v : H} (hv : v ∈ orbit (time R)) : V v ∈ orbit (time R) := by
  have h : (fun t => time R t (V v)) = fun t => V (time R (q⁻¹ * t) v) := by
    funext t
    rw [d.time_eq,mul_inv_cancel_left₀ d.positive.ne']
  rw [mem_orbit,h]
  exact (V.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
    ((mem_orbit.mp hv).comp (contDiff_const.mul contDiff_id))

theorem field_scale {r : ℝ} (hr : 0 < r) (v : orbit (time R)) :
    (g.heated hR hT).field hc (window (q * r) (mul_pos d.positive hr)) ⟨V v,d.orbit_mem v.property⟩ =
      q⁻¹ • V ((g.heated hR hT).field hc (window r hr) v) := by
  have hl : Tendsto (fun a : ℝ => q * a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Continuous fun a : ℝ => q * a := continuous_const.mul continuous_id
      simpa only [mul_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact mul_pos d.positive ha
  have h₁ := ((g.heated hR hT).field_tendsto hc (window (q * r) (mul_pos d.positive hr))
    ⟨V v,d.orbit_mem v.property⟩).comp hl
  have h₂ := ((V.continuous.tendsto _).comp ((g.heated hR hT).field_tendsto hc (window r hr) v)).const_smul q⁻¹
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h₃ := d.smeared_eq hR hr ha v.val
  change q⁻¹ • V (smeared hR _ (window r hr) v.val) = smeared hR _ _ (V v.val)
  rw [h₃,smul_smul,inv_mul_cancel₀ d.positive.ne',one_smul]

/-- The defect of the current is rescaled by the dilation. -/
theorem defect_scale (hL : Localized Ω (g.heated hR hT) hc (fun i : {r : ℝ // 0 < r} => A i.val)
      (fun i => B i.val) (fun i => window i.val i.property))
    (i : {r : ℝ // 0 < r}) (X : H →L[ℂ] H) (hX : X ∈ hL.current.ops i) :
    ∃ j Y, ∃ hY : Y ∈ hL.current.ops j, Y Ω = V (X Ω) ∧
      hL.current.defect hY hL.current.base = (q⁻¹ : ℂ) • V (hL.current.defect hX hL.current.base) := by
  have hconj (T : H →L[ℂ] H) (w : H) : V.conjStarAlgEquiv T (V w) = V (T w) := by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,V.symm_apply_apply]
  have hYΩ (T : H →L[ℂ] H) : V.conjStarAlgEquiv T Ω = V (T Ω) := by
    have h := hconj T Ω
    rwa [d.vacuum] at h
  have hr (x : H) : (q⁻¹ : ℝ) • x = (q⁻¹ : ℂ) • x := by
    rw [← Complex.ofReal_inv]
    exact (Complex.coe_smul _ _).symm
  let j : {r : ℝ // 0 < r} := ⟨q * i.val,mul_pos d.positive i.property⟩
  have hY : V.conjStarAlgEquiv X ∈ smooth (time R) (A j.val) := d.smooth_mem i.property hX
  refine ⟨j,_,hY,hYΩ X,?_⟩
  have h₁ := d.field_scale hR hT hc i.property ⟨X Ω,smooth_orbit hX (fixed_orbit hL.fixed)⟩
  have h₂ := d.field_scale hR hT hc i.property ⟨Ω,fixed_orbit hL.fixed⟩
  have h₃ : (⟨V.conjStarAlgEquiv X Ω,smooth_orbit hY (fixed_orbit hL.fixed)⟩ : orbit (time R)) =
      ⟨V (X Ω),d.orbit_mem (smooth_orbit hX (fixed_orbit hL.fixed))⟩ := Subtype.ext (hYΩ X)
  have h₄ : (⟨Ω,fixed_orbit hL.fixed⟩ : orbit (time R)) =
      ⟨V Ω,d.orbit_mem (fixed_orbit hL.fixed)⟩ := Subtype.ext d.vacuum.symm
  change derive (time R) (V.conjStarAlgEquiv X) Ω -
    ((g.heated hR hT).field hc (window j.val j.property) ⟨V.conjStarAlgEquiv X Ω,_⟩ -
      V.conjStarAlgEquiv X ((g.heated hR hT).field hc (window j.val j.property) ⟨Ω,_⟩)) =
    (q⁻¹ : ℂ) • V (derive (time R) X Ω - ((g.heated hR hT).field hc (window i.val i.property) ⟨X Ω,_⟩ -
      X ((g.heated hR hT).field hc (window i.val i.property) ⟨Ω,_⟩)))
  have h₅ := (congrArg ((g.heated hR hT).field hc (window j.val j.property)) h₄).trans h₂
  rw [h₃,h₁,h₅,d.derive_eq hX,smul_apply,hYΩ,hr,hr,map_smul,hconj]
  simp only [map_sub,smul_sub]

end Dilation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
