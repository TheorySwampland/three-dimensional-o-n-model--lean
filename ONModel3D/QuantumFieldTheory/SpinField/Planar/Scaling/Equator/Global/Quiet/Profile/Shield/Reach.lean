module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Change

/-! Both consequences of a series of cuts use the same endpoint regions.
The outer source may continue beyond the finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed
open Price (mean Charged)

variable {Ω D S T : Finset Site} {a : Site → ℝ} {R n d : ℕ} {k U ε : ℝ} {F : Observable}

/-- Screening at distance d with inner observation radius R. -/
structure Screened (Ω : Finset Site) (a : Site → ℝ) (R d : ℕ) (ε : ℝ) : Prop where
  change : ∀ F U, Charged Ω (Ω ∩ box (8*R)) (Ω ∩ box R) a F U →
    ∀ v : Site → ℝ, 0 ≤ v → (∀ x ∈ box d, v x = 0) →
      |mean Ω (a+v) F - mean Ω a F| ≤ ε * U
  pair : ∃ r ≤ d, ∀ F G U V, Charged Ω (Ω ∩ box (8*R)) (Ω ∩ box R) a F U →
    Charged Ω (Ω \ box r) (Ω \ box d) a G V → |cov Ω a F G| ≤ ε * U * V

private theorem enlarge (h : Charged Ω D S a F U) (hs : S ⊆ T) : Charged Ω D T a F U := by
  obtain ⟨P,hP,hp,h₁,h₂⟩ := h.representative
  refine ⟨h.bounded,h.support.mono (Finset.coe_subset.mpr hs),P,hP,
    hp.mono (Finset.coe_subset.mpr hs),h₁,fun Y hY hy => ?_⟩
  exact h₂ Y hY (hy.mono (Finset.coe_subset.mpr
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hs)))

theorem Stack.reach (h : Stack Ω a k R (n+1)) (o : ↥Ω) (hR : 8 ≤ R)
    (ha : 0 ≤ a) (hk : 1 < k) (hd : 1024 * radius R (n+1) ≤ d)
    (he : attenuation k n ≤ ε) : Screened Ω a R d ε := by
  constructor
  · intro F U hf v hv hs
    have hl : ∀ x ∉ Ω \ box (512*radius R (n+1)-1), part Ω v x = 0 := by
      intro x hx
      by_cases hΩ : x ∈ Ω
      · have hm : x ∈ box (512*radius R (n+1)-1) := Classical.byContradiction fun hm =>
          hx (Finset.mem_sdiff.mpr ⟨hΩ,hm⟩)
        exact (ite_eq_left hΩ).trans (hs _ (Critical.Cut.box_subset (by omega) hm))
      · exact ite_eq_right hΩ
    have hm : mean Ω (a+v) F = mean Ω (a + part Ω v) F := by
      rw [← Price.mean_part (Finset.Subset.refl Ω) (a+v),
        ← Price.mean_part (Finset.Subset.refl Ω) (a + part Ω v)]
      refine congrArg (fun g => mean Ω g F) ?_
      funext x
      by_cases hx : x ∈ Ω <;> simp [part,hx]
    rw [hm]
    exact (h.change o hR ha hk hf (part_nonneg Ω hv) hl).trans
      (mul_le_mul_of_nonneg_right he hf.nonneg)
  refine ⟨8*radius R (n+1),by omega,fun F G U V hf hg => ?_⟩
  have hsub : Ω \ box d ⊆ Ω \ box (512*radius R (n+1)-1) :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Critical.Cut.box_subset (by omega))
  exact (h.charged o hR ha hk hf (enlarge hg hsub)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hf.nonneg) hg.nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
end
