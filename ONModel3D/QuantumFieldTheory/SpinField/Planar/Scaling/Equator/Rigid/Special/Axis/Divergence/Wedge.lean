module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Product
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Locality of derivatives in every open region gives locality of the
undifferentiated tests in every wedge. The modular groups of the
wedges then act on the spectral space by its affine boosts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence

open MeasureTheory Set Vacuum Margin UniqueCFT.Cap
open Turn (Event origin eventFrame)
open Critical.Rotation (EnergyPoint Plane)
open Crossing (Contains right left motion_eq)
open NonGaussian.Harmonic.Spectrum (Law Radial energyWeight continuous_chart)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector
open scoped ContDiff

variable {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ} {q C : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {G : Ground E} {R : ℝ → Motion E}

/-- Almost no frequency lies on a spatial coordinate line. -/
theorem momentum_ne (h : Law P σ) (hr : Radial P) (hp : ∀ᵐ z ∂σ, 0 < z.1) (i : Fin 2) :
    ∀ᵐ z ∂σ, z.2 i ≠ 0 := by
  let N : Set Plane := {y | y i = 0}
  have hN : MeasurableSet N := (PiLp.continuous_apply 2 _ i).measurable (measurableSet_singleton 0)
  have hv : volume N = 0 := by
    let S : Submodule ℝ Plane := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
    refine Measure.addHaar_submodule volume S fun he => ?_
    have hm : (EuclideanSpace.single i (1:ℝ) : Plane) ∈ S := he ▸ Submodule.mem_top
    have : (EuclideanSpace.single i (1:ℝ) : Plane) i = 0 := hm
    simp at this
  have hz : (σ.withDensity energyWeight) {z | z.2 i = 0} = 0 := by
    have hh : NonGaussian.Harmonic.Spectrum.weighted σ (univ ×ˢ N) = 0 := by
      rw [h.product hr,Measure.prod_prod,hv,mul_zero]
    rw [NonGaussian.Harmonic.Spectrum.weighted,Measure.map_apply continuous_chart.measurable (MeasurableSet.univ.prod hN)] at hh
    exact measure_mono_null (show {z : EnergyPoint | z.2 i = 0} ⊆
      NonGaussian.Harmonic.Spectrum.chart ⁻¹' (univ ×ˢ N) from
      fun _ hz => ⟨mem_univ _,hz⟩) hh
  have he : Measurable energyWeight := by unfold energyWeight; fun_prop
  have ha : ∀ᵐ z ∂σ.withDensity energyWeight, z.2 i ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using hz
  filter_upwards [(ae_withDensity_iff he).mp ha,hp] with z h₁ h₂
  exact h₁ (ENNReal.ofReal_pos.mpr h₂).ne'

private def ahead : Event := (0,EuclideanSpace.single 0 1)

private def turned (θ : ℝ) : Event := (0,Turn.spin θ (EuclideanSpace.single 0 1))

private theorem frame_ahead (t θ r : ℝ) (p : Event) :
    eventFrame t θ (p + r • ahead) = eventFrame t θ p + r • turned θ := by
  rw [Turn.eventFrame_apply,Turn.eventFrame_apply]
  refine Prod.ext ?_ ?_
  · simp [ahead,turned]
  simp only [ahead,turned,Prod.snd_add,Prod.smul_snd]
  rw [add_right_comm,map_add,map_smul]

private theorem turned_origin (θ : ℝ) (z : EnergyPoint) :
    origin (turned θ) z = (Turn.pull θ z).2 0 := by
  simp [origin,turned,Turn.spin_zero,Turn.spin_one,Turn.pull,NonGaussian.Harmonic.Spectrum.rotate,
    Turn.spin_symm_apply]
  ring

private theorem pulled (t θ : ℝ) (V : Region) (p : Event) :
    eventFrame t θ p ∈ location 0 ⁻¹' (Turn.frame t θ '' V) ↔ location 0 p ∈ V := by
  rw [mem_preimage,Turn.eventFrame_location]
  exact (Turn.frame t θ).injective.mem_set_image

omit [CompleteSpace E] in
private theorem framed (h : Law P σ) (hr : Radial P) (t θ : ℝ) {V : Region}
    {L : ClosedSubmodule ℝ E} (hl : Contains J (location 0 ⁻¹' (Turn.frame t θ '' V)) L) :
    Contains (J.comp (frameAction h hr θ t)) (location 0 ⁻¹' V) L := by
  intro f v hf hc hv hp
  refine hl.image (eventFrame t θ) (Turn.eventFrame_inverse_smooth t θ)
    (Turn.eventFrame_preserving t θ) hf hc (v := frameAction h hr θ t v) ?_
    fun p h' => (pulled t θ V p).mpr (hp h')
  filter_upwards [frameAction_apply h hr θ t v,
    (Turn.pull_preserving h hr θ).quasiMeasurePreserving.ae_eq_comp hv] with z hz h'
  change v (Turn.pull θ z) = ∫ p, (f p : ℂ) * Boost.wave (origin p (Turn.pull θ z)) at h'
  rw [hz,h',← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [Turn.eventFrame_origin,Boost.wave_add]
  ring

/-- Directional derivatives of tests in an open region lie in its real local space. -/
def InNet (G : Ground E) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) : Prop :=
  ∀ U : Region, IsOpen U → Derives J (location 0 ⁻¹' U) (network G U)

private theorem stable (t θ : ℝ) {V : Region} {c : ℝ}
    (hs : ∀ p : Event, location 0 p ∈ V → ∀ r : ℝ, 0 ≤ r → location 0 (p + (r*c) • ahead) ∈ V) :
    ∀ p ∈ location 0 ⁻¹' (Turn.frame t θ '' V), ∀ r : ℝ, 0 ≤ r →
      p + r • (c • turned θ) ∈ location 0 ⁻¹' (Turn.frame t θ '' V) := by
  intro p hp r hr
  obtain ⟨p,rfl⟩ := (eventFrame t θ).surjective p
  rw [smul_smul,← frame_ahead]
  exact (pulled t θ V _).mpr (hs p ((pulled t θ V p).mp hp) r hr)

theorem InNet.wedges [SFinite σ] (hl : InNet G J) (h : Law P σ) (hr : Radial P) (hq : 0 < q)
    (hcap : σ.map Prod.fst ≤ ENNReal.ofReal C • Spectral.weight q) (t θ : ℝ) :
    Contains (J.comp (frameAction h hr θ t)) right (network G (Turn.frame t θ '' region 0)) ∧
    Contains (J.comp (frameAction h hr θ t)) left (network G (Turn.frame t θ '' opposite 0)) := by
  have hn := (Turn.pull_preserving h hr θ).quasiMeasurePreserving.ae
    (momentum_ne h hr (energy_pos hcap) 0)
  have ho (c : ℝ) (hc : c ≠ 0) : ∀ᵐ z ∂σ, origin (c • turned θ) z ≠ 0 := by
    filter_upwards [hn] with z hz
    have he : origin (c • turned θ) z = c * origin (turned θ) z := by
      simp only [origin,Prod.smul_fst,Prod.smul_snd,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [he,turned_origin]
    exact mul_ne_zero hc hz
  have hm (f : Event → ℝ) := transform_memLp (f := f) hq hcap
  have hp (p : Event) (s : ℝ) : (p + s • ahead).1 = p.1 ∧ (p + s • ahead).2 0 = p.2 0 + s := by
    simp [ahead]
  constructor
  · have hi := framed h hr t θ ((hl _ ((Turn.frame t θ).isOpen_image.mpr (isOpen_region 0))).ray
      (stable t θ (c := 1) fun p hh r hr' => by
        rw [Turn.location_wedge_iff] at hh ⊢
        rw [(hp p _).1,(hp p _).2]
        linarith only [hh,hr']) (ho 1 one_ne_zero) hm)
    rwa [show location 0 ⁻¹' region 0 = right from Set.ext Turn.location_wedge_iff] at hi
  have hi := framed h hr t θ ((hl _ ((Turn.frame t θ).isOpen_image.mpr (isOpen_opposite 0))).ray
    (stable t θ (c := -1) fun p hh r hr' => by
      rw [Turn.location_opposite_iff] at hh ⊢
      rw [(hp p _).1,(hp p _).2]
      linarith only [hh,hr']) (ho (-1) (by norm_num)) hm)
  rwa [show location 0 ⁻¹' opposite 0 = left from Set.ext Turn.location_opposite_iff] at hi

theorem InNet.transports [SFinite σ] (hl : InNet G J) (h : Law P σ) (hr : Radial P) (hq : 0 < q)
    (hcap : σ.map Prod.fst ≤ ENNReal.ofReal C • Spectral.weight q)
    (H : Shift G) (hV : ∀ θ, R θ G.vacuum = G.vacuum)
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (G.net.alg V) = G.net.alg (rotate θ '' V)) : Boost.Transports G J := by
  intro f x hx t θ s
  let U := J.comp (frameAction h hr θ t)
  let M := G.net.alg (wedge t 0 θ)
  have hs : StandardAt M G.vacuum := Turn.standard H hV hR t θ
  let S := standard hs.1 hs.2
  obtain ⟨hi,hi'⟩ := hl.wedges h hr hq hcap t θ
  have h₁ : Contains U right S.toClosedSubmodule := by
    rw [network,Turn.frame_region H hR] at hi
    exact hi
  have h₂ : Contains U left S.toClosedSubmodule.symplComp := by
    intro g v hg hc hv hp
    exact commutant_le M G.vacuum (localSpace_mono (Turn.frame_opposite_le H hR t θ)
      G.vacuum (hi' g v hg hc hv hp))
  refine ⟨_,conjugatedBoost_transform h hr θ t s x f hx,?_⟩
  have he := motion_eq h hr rfl hq hcap h₁ h₂ s (frameInverse h hr θ t x)
  have hx' : U (frameInverse h hr θ t x) = J x :=
    congrArg J (frame_rightInverse h hr θ t x)
  rw [hx'] at he
  rw [boostAt_eq hs,Real.log_exp]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence
end
