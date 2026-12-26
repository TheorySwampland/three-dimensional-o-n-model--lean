module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Density
import Mathlib.Tactic.Linarith

/-! Equality in the arithmetic-geometric mean bound. Applied to the two transported
densities this yields the same conclusion as vanishing of their relative entropies,
without requiring any integrability hypothesis on their logarithms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set

section Average

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {p u v : Ω → ℝ}

private theorem ae_eq_of_integral_le (hp : Integrable p m) (hu : Integrable u m)
    (hle : p ≤ᵐ[m] u) (hint : (∫ x, u x ∂m) ≤ ∫ x, p x ∂m) : p =ᵐ[m] u := by
  have hn : 0 ≤ᵐ[m] u - p := hle.mono fun _ hx => sub_nonneg.mpr hx
  have hz : (∫ x, (u - p) x ∂m) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [integral_sub' hu hp]
    exact sub_nonpos.mpr hint
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (hu.sub hp)).mp hz] with x hx
  exact (sub_eq_zero.mp hx).symm

theorem ae_eq_of_balance (hp : Integrable p m) (hu : Integrable u m) (hv : Integrable v m)
    (hp' : (∫ x, p x ∂m) = 1) (hu' : (∫ x, u x ∂m) ≤ 1) (hv' : (∫ x, v x ∂m) ≤ 1)
    (hb : ∀ᵐ x ∂m, 0 ≤ p x ∧ 0 ≤ u x ∧ 0 ≤ v x ∧ p x ^ 2 ≤ u x * v x) :
    p =ᵐ[m] u := by
  have hle : p + p ≤ᵐ[m] u + v := by
    filter_upwards [hb] with x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    apply (sq_le_sq₀ (add_nonneg h1 h1) (add_nonneg h2 h3)).mp
    nlinarith only [h4, sq_nonneg (u x - v x)]
  have hsum : p + p =ᵐ[m] u + v := by
    apply ae_eq_of_integral_le (hp.add hp) (hu.add hv) hle
    rw [integral_add' hu hv, integral_add' hp hp, hp']
    exact add_le_add hu' hv'
  filter_upwards [hb, hsum] with x hx he
  have e : v x = p x + p x - u x := by
    change p x + p x = u x + v x at he
    linarith
  have hm := hx.2.2.2
  rw [e] at hm
  nlinarith only [hm, sq_nonneg (p x - u x)]

end Average

variable {ι : Type*} [Fintype ι] {a d : ι → ℝ} {S : Set (ι → ℝ)}
  {p J : (ι → ℝ) → ℝ} {μ : Measure (ι → ℝ)} {U : (ι → ℝ) → ι → ℝ}
local notation "E" => (ι → ℝ)

/-- A map which raises every coordinate and preserves the weighted volume must
fix almost every point. -/
theorem Area.ae_identity (h : Area S U J) (hp : HasDensity (Icc a d) p μ)
    (hS : MeasurableSet S) (hs : S ⊆ Icc a d) (ha : ∀ᵐ x ∂μ, x ∈ S)
    (hU : MapsTo U S (Icc a d)) (hraise : ∀ x ∈ S, x ≤ U x)
    (he : ∀ᵐ x ∂volume.restrict S, p x = |J x| * p (U x)) : ∀ᵐ x ∂μ, U x = x := by
  have hv : volume.restrict S = volume.restrict (Icc a d) := by
    have e := Measure.restrict_eq_self_of_ae_mem
      ((hp.restrict_absolutelyContinuous measurableSet_Icc).ae_le ha)
    rwa [Measure.restrict_restrict hS, inter_eq_self_of_subset_left hs] at e
  apply (hp.restrict_ac ha).ae_le
  simp only [funext_iff]
  apply ae_all_iff.mpr
  intro i
  let F : E → ℝ := fun x => p x * (x i - a i)
  have hi : IntegrableOn F (Icc a d) :=
    (hp.continuousOn.mul ((continuous_apply i).sub continuous_const).continuousOn
      ).integrableOn_compact isCompact_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc a d)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (hp.pos x hx).le (sub_nonneg.mpr (hx.1 i))
  obtain ⟨hu, hu'⟩ := h.change F (hi.mono_set hU.image_subset)
  have hle : (∫ x in S, |J x| * F (U x)) ≤ ∫ x in S, F x := by
    rw [hu', hv]
    exact setIntegral_mono_set hi hn (Filter.Eventually.of_forall fun _ hx => hU.image_subset hx)
  have he' : F =ᵐ[volume.restrict S] fun x => |J x| * F (U x) := by
    apply ae_eq_of_integral_le (hi.mono_set hs) hu _ hle
    filter_upwards [he, ae_restrict_mem hS] with x hx hx'
    dsimp only [F]
    rw [← mul_assoc, ← hx]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hraise x hx' i) _) (hp.pos x (hs hx')).le
  filter_upwards [he', he, ae_restrict_mem hS] with x hx hxp hx'
  dsimp only [F] at hx
  rw [← mul_assoc, ← hxp] at hx
  exact (sub_left_injective (mul_left_cancel₀ (hp.pos x (hs hx')).ne' hx)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
