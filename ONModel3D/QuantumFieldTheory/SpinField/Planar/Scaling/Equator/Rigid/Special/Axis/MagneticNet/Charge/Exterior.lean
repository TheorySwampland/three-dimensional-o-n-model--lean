module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Propagation from one open set to the exterior of a closed disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge

open Set Metric

private theorem exterior_preconnected (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (closedBall z r)ᶜ := by
  let f : ℂ × ℝ → ℂ := fun p => z + p.2 • p.1
  have hf : Continuous f := continuous_const.add (continuous_snd.smul continuous_fst)
  have himage : f '' (sphere (0 : ℂ) 1 ×ˢ Ioi r) = (closedBall z r)ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨u,t⟩, ⟨hu, ht⟩, rfl⟩
      have hnorm : ‖u‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hu
      have ht' : r < t := ht
      have hpos := hr.trans ht'
      simpa only [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm, f,
        add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hnorm, mul_one] using ht'
    · intro hy
      have hdist : r < ‖y - z‖ := by
        simpa only [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm] using hy
      have hpos := hr.trans hdist
      refine ⟨(‖y - z‖⁻¹ • (y - z), ‖y - z‖), ⟨?_, hdist⟩, ?_⟩
      · rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      · change z + ‖y - z‖ • (‖y - z‖⁻¹ • (y - z)) = y
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
  rw [← himage]
  have hdim : 1 < Module.rank ℝ ℂ :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide)
  exact ((isPreconnected_sphere hdim 0 1).prod isPreconnected_Ioi).image f hf.continuousOn

theorem exterior_cover {z : ℂ} {r : ℝ} (hr : 0 < r) (P : Set ℂ → Prop)
    (hstart : ∃ U : Set ℂ, IsOpen U ∧ (U ∩ (closedBall z r)ᶜ).Nonempty ∧ P U)
    (hstep : ∀ x ∈ (closedBall z r)ᶜ, ∃ V : Set ℂ,
      IsOpen V ∧ x ∈ V ∧ ∀ U, IsOpen U → (U ∩ V).Nonempty → P U → P V) :
    ∀ x ∈ (closedBall z r)ᶜ, ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ P V := by
  let E := (closedBall z r)ᶜ
  let G := ⋃₀ {U : Set ℂ | IsOpen U ∧ P U}
  have hG : IsOpen G := isOpen_sUnion (fun _ hU => hU.1)
  have hcover : E ⊆ G ∪ interior Gᶜ := by
    intro x hx
    by_cases hxG : x ∈ G
    · exact Or.inl hxG
    obtain ⟨V, hV, hxV, hprop⟩ := hstep x hx
    have hbad : V ⊆ Gᶜ := by
      intro y hyV hyG
      obtain ⟨U, ⟨hU, hPU⟩, hyU⟩ := mem_sUnion.mp hyG
      have hPV := hprop U hU ⟨y, hyU, hyV⟩ hPU
      exact hxG (mem_sUnion.mpr ⟨V, ⟨hV, hPV⟩, hxV⟩)
    exact Or.inr (interior_maximal hbad hV hxV)
  have hdisjoint : E ∩ (G ∩ interior Gᶜ) = ∅ :=
    eq_empty_of_forall_notMem fun _ h => (interior_subset h.2.2) h.2.1
  have hside := isPreconnected_iff_subset_of_disjoint.mp (exterior_preconnected z hr)
    G (interior Gᶜ) hG isOpen_interior hcover hdisjoint
  obtain ⟨U, hU, ⟨y, hyU, hyE⟩, hPU⟩ := hstart
  have hyG : y ∈ G := mem_sUnion.mpr ⟨U, ⟨hU, hPU⟩, hyU⟩
  have hwhole : E ⊆ G :=
    hside.resolve_right fun h => (interior_subset (h hyE)) hyG
  intro x hx
  obtain ⟨V, ⟨hV, hPV⟩, hxV⟩ := mem_sUnion.mp (hwhole hx)
  exact ⟨V, hV, hxV, hPV⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge
end
