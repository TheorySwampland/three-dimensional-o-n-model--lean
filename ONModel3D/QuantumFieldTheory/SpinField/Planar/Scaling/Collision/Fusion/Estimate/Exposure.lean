module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Exposure.Graph

/-!
# One far mark and three near visits

In the estimate of xy-cft/endpoint/fusion.md (4) the far mark supplies
the mass factor. Both charge orders are available here, so the bound
on the three remaining marks applies to the full occupation times.
All near readings are taken on the same finite free graph.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate

open Filter MeasureTheory NonGaussian Bridge Bridge.Arm
open Bridge.Occupation (time time_bound time_measurable)
open Exposure

variable {ν : State} {Λ Y : Finset Site} {r : ℕ} {L : ℝ}

private theorem marked {ρ : Slope} (hν : IsFreeBoundaryState betaChi ν) (a b d : ↥Λ)
    (j : Site → ↥Λ) (hj : ∀ y ∈ Y, (j y).val = y) (hL : 0 ≤ L)
    (hc : ChargesAt ρ ν d.val a.val b.val Y r L) (hc' : ChargesAt ρ ν d.val b.val a.val Y r L) :
    NearLeg.MarkedLaw (tilted a b d) (fun y => time (j y)) Y 3 r ρ.val
      (max L (H ν d.val a.val b.val)) := by
  refine ⟨fun _ _ => time_measurable _, fun _ _ => time_bound _, ?_, ?_⟩
  · intro y _
    refine le_trans (integral_mono_of_nonneg
      (Eventually.of_forall fun s => pow_nonneg (time_bound (j y) s).1 3)
      (integrable_const (1 : ℝ))
      (Eventually.of_forall fun s => pow_le_one₀ (time_bound (j y) s).1
        (time_bound (j y) s).2)) ?_
    rw [integral_const, smul_eq_mul, mul_one]
    exact (mass_le hν a b d).trans (le_max_right _ _)
  · intro l hl hr t ht hd
    have hm (i) : (j (t i)).val ∈ Y := by rw [hj _ (ht i)]; exact ht i
    have hs : Pairwise fun i k => (l : ℝ) ≤ dist (j (t i)).val (j (t k)).val := by
      intro i k hik
      rw [hj _ (ht i), hj _ (ht k)]
      exact hd hik
    rw [integral_tilted]
    exact (four_at ρ hν a b d hL hc hc' hl hr (j ∘ t) hm hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Choose one volume large enough for all the lower bounds on Y.
The mass and separated third moment already satisfy their final upper
bounds in every such volume. -/
theorem exposure_at (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) : ExposureAt ρ ν := by
  intro x u v Y r L hL hc hc' ε hε
  have he : ∀ᶠ Λ : Finset Site in atTop, ∀ y ∈ Y,
      excess ν x u v y ≤ finiteExcess Λ x u v y + ε := by
    refine (eventually_all_finset Y).mpr fun y _ => ?_
    filter_upwards [(tendsto_finiteExcess hν x u v y).eventually_const_lt
      (sub_lt_self _ hε)] with Λ h
    exact sub_le_iff_le_add.mp h.le
  obtain ⟨Λ, hΛ, hs, h⟩ := ((eventually_ge_atTop ({0,x,u,v} : Finset Site)).and
    ((eventually_ge_atTop Y).and he)).exists
  let a : ↥Λ := ⟨u, hΛ (by simp)⟩
  let b : ↥Λ := ⟨v, hΛ (by simp)⟩
  let d : ↥Λ := ⟨x, hΛ (by simp)⟩
  let j := retract (Λ := Λ) (show (0 : Site) ∈ Λ from hΛ (by simp))
  have hj (y : Site) (hy : y ∈ Y) : (j y).val = y := retract_val _ (hs hy)
  refine ⟨History ↥Λ, inferInstance, tilted a b d, inferInstance, fun y => time (j y),
    mass_le hν a b d, ?_, marked hν a b d j hj hL hc hc'⟩
  intro y hy
  have ht := lower a b d (j y)
  rw [hj y hy] at ht
  exact (h y hy).trans (add_le_add_left ht _)

theorem exposure (hν : IsFreeBoundaryState betaChi ν) : Exposure ν :=
  exposure_at Slope.base hν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate
end
