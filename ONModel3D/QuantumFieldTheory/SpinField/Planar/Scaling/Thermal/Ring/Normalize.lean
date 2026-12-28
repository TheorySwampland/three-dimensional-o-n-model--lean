module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight

/-! The two end cuts cost a uniform factor in the normalization of the
annular weight. Only the inverse tilt is tested on the heated belt. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Restore

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian Stress.Fixed.Construction.WallGate
open NonGaussian.Threshold (betaChi_pos)
open Delete (cutBox cost)
open Thermal.Ring (radius)
open Ring.Lattice (band graph state retain retain_map shift continuous_shift)
open Ring.Endpoint (angles spin continuous_spin)

variable {K R n B : ℕ} {b : ℝ} {p : Wall.Pair} {Λ Ω : Finset Site}

theorem restrict_average (h : Λ ⊆ Ω) (hi : band K R ⊆ Λ)
    (hb : 0 ≤ b) {F : SpinConfiguration 2 → ℝ} (hf : Continuous F)
    (hd : DependsOn F (band K R : Set Site)) :
    (∫ z, F (spin Ω z) ∂(angles (retain Λ Ω K R hb)).toMeasure) =
      ∫ σ, F σ ∂(Delete.region Λ K R hb).toMeasure := by
  have ha : Continuous fun z => F (spin Λ z) := hf.comp (continuous_spin Λ)
  rw [Delete.region_integral _ _ _ hb hf, ← retain_map h K R hb, integral_map
    (Finset.measurable_restrict₂ (X := fun _ => Circle) h).aemeasurable
    ha.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => hd ?_)
  intro x hx
  rw [spin, spin, fillRegion, fillRegion, dite_eq_left (h (hi hx)), dite_eq_left (hi hx)]
  rfl

/-- The same comparison holds for every nonnegative continuous test
of all the spins in the weakened band. -/
theorem average (hcur : Current.BoundedTwist) :
    ∃ D > (0 : ℝ), ∀ {B K n : ℕ} {p : Wall.Pair}, Wall.Geometry p B K n →
      ∀ b, ∀ hb : b ∈ Set.Icc 0 betaChi, ∀ F : SpinConfiguration 2 → ℝ,
        Continuous F → (∀ σ, 0 ≤ F σ) → DependsOn F (band K (radius B K n) : Set Site) →
        (∫ σ, F σ ∂(state K (radius B K n) b).toMeasure) ≤
          D * ∫ σ, F σ ∂(Delete.region (cutBox B K n) K (radius B K n) hb.1).toMeasure := by
  obtain ⟨C, hC, h⟩ := hcur
  refine ⟨cost C, Delete.cost_pos C, ?_⟩
  intro B K n P hg b hb F hf hp hd
  have hk : 1 ≤ K := Nat.le_trans (by decide : 1 ≤ 256) hg.size
  have hR := Delete.radius_lower hg.collar hg.fits
  have hKR := hR.trans (Nat.le_mul_of_pos_left _ hk)
  have hA := Delete.two_collars hk hR hC.le (h _ (by omega)) (h _ (by omega))
  refine le_of_tendsto (Ring.Lattice.tendsto_average K (radius B K n) hb.1 hf) ?_
  filter_upwards [eventually_ge_atTop (cutBox B K n)] with Ω hΩ
  rw [← restrict_average hΩ (band_subset hg) hb.1 hf hd]
  refine finite Ω hg hb (hA Ω) (hf.comp (continuous_spin Ω)) (fun _ => hp _) ?_
  intro z w hzw
  apply hd
  intro x hx
  have hxΩ := hΩ (band_subset hg hx)
  have he := hzw ⟨x, hxΩ⟩ (mem_region.mpr hx)
  simp only [spin, fillRegion, dite_eq_left hxΩ]
  exact congrArg XY.point.symm he

/-- Both normalization integrals use the unheated measure on their own
volume. The constant includes neither a dose factor nor a volume factor. -/
theorem normalization (hcur : Current.BoundedTwist) :
    ∃ D > (0 : ℝ), ∀ {B K n : ℕ} {p : Wall.Pair}, Wall.Geometry p B K n →
      ∀ b ∈ Set.Icc 0 betaChi,
        (∫ σ, Real.exp (shift K (radius B K n) b σ)
          ∂(Delete.region (cutBox B K n) K (radius B K n) betaChi_pos.le).toMeasure) ≤
        D * ∫ σ, Real.exp (shift K (radius B K n) b σ) ∂(XY.freeState betaChi).toMeasure := by
  obtain ⟨D, hD, h⟩ := average hcur
  refine ⟨D, hD, fun {B K n p} hg b hb => Delete.partition_of_inverse
    (band_subset hg) hb.1 ?_⟩
  exact h hg b hb _ (continuous_shift _ _ _).neg.rexp (fun _ => (Real.exp_pos _).le)
    (fun _ _ hστ => congrArg (fun x => Real.exp (-x)) (Delete.shift_depends _ _ _ hστ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Restore
