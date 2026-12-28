module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Endpoint
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Fixed translations of logarithmic scale at the two ends of the
heated orbit. Every such shift uses the two-point profile of the
endpoint, even before scale invariance has been proved there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Infrared (zoom spatial cluster)
open Critical.Interaction (Scales)

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {s : ℕ → ℝ} {η Δ : ℝ}

def flow (P : FieldLaw 2) (G : ℝ → ℝ) (t : ℝ) : FieldLaw 2 := zoom P G (Real.exp t)

/-- A weak cluster at the infrared end can be realized with all
mixed moments on a sequence of logarithmic times diverging to infinity. -/
theorem Orbit.realize (h : Orbit P G η) (hQ : Q ∈ cluster P G) :
    ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ HasFieldLimit atTop (flow P G ∘ s) Q := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨R, hR, hl⟩ := hQ
  let s := Real.log ∘ R
  have hs : Tendsto s atTop atTop := Real.tendsto_log_atTop.comp hR
  have he : Tendsto (fun i => zoom P G (Real.exp (s i))) atTop (𝓝 Q) := by
    refine hl.congr' ?_
    filter_upwards [hR.eventually_gt_atTop 0] with i hi
    rw [show Real.exp (s i) = R i from Real.exp_log hi]
    rfl
  obtain ⟨k, W, hk, hw, _⟩ := h.extract (R := fun i => Real.exp (s i))
    (Eventually.of_forall fun _ => Real.exp_pos _)
  have heq : W = Q := tendsto_nhds_unique hw.1 (he.comp hk.tendsto_atTop)
  subst W
  exact ⟨s ∘ k, hs.comp hk.tendsto_atTop, hw⟩

theorem Orbit.shift (h : Orbit P G η) (hl : HasFieldLimit atTop (flow P G ∘ s) Q) (t : ℝ) :
    HasFieldLimit atTop (fun i => flow P G (s i + t)) (flow Q (profile Q) t) := by
  let R := Real.exp ∘ s
  have hR : ∀ᶠ i in atTop, 0 < R i := Eventually.of_forall fun _ => Real.exp_pos _
  have hx (r : ℝ) (hr : 0 < r) := h.tests.ratio_limit hR hl hr
  have hp := (h.strict.limit (F := profile Q) hR hx).2.positive _ (Real.exp_pos t)
  have hc := (hx _ (Real.exp_pos t)).sqrt.inv₀ (Real.sqrt_pos.mpr hp).ne'
  have he (i : ℕ) : flow P G (s i + t) =
      zoom (zoom P G (R i)) (fun r => G (r * R i) / G (R i)) (Real.exp t) := by
    have hi : 0 < R i := Real.exp_pos _
    rw [Infrared.zoom_zoom P hi (Real.exp_pos t) (h.strict.positive _ hi), flow, Real.exp_add]
    exact congrArg (zoom P G) (mul_comm _ _)
  simp_rw [he]
  exact fieldLimit_map_smul (precomp_limit hl (spatial (Real.exp t))) hc

/-- The dimension interval follows from the same uniform power bounds
at a scale-invariant endpoint. -/
theorem Orbit.dimension (h : Orbit P G η) (hl : HasFieldLimit atTop (flow P G ∘ s) Q)
    (hQ : Scales Q Δ) : 1 / 2 < Δ ∧ Δ < 3 / 4 := by
  have hR : ∀ᶠ i in atTop, 0 < (Real.exp ∘ s) i :=
    Eventually.of_forall fun _ => Real.exp_pos _
  have hr (t : ℝ) (ht : 0 < t) := h.tests.ratio_limit hR hl ht
  obtain ⟨h₁, hs⟩ := h.strict.limit (F := profile Q) hR hr
  exact hs.dimension fun _ ht => h.tests.profile_scale hR hl h₁ hQ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
