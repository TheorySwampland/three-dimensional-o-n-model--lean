module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Limit
import Mathlib.Tactic.Positivity

/-! Linear solutions on growing windows with one fixed central pin.
The error is confined to a geometrically decaying left boundary term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Filter Finset Meet.Green Meet.Resolvent
open Chain.Scale.Report.Gain.Carrier.Recursion
open scoped Topology

variable {H E X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : H →L[ℝ] H} {P : H →L[ℝ] X} {ρ C : ℝ}
    {M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C} {F : E →L[ℝ] H} {R : H →L[ℝ] E}
    {n : ℕ} {W : ℤ → ℕ → E →L[ℝ] E}
    {σ : Type*} {l : Filter σ} {K : σ → ℕ} {c L t : ℝ}
    {V : σ → ℤ → ℕ → E →L[ℝ] E}

/-- The pin may be rescaled later by a measured isomorphism. -/
structure Window (l : Filter σ) (K : σ → ℕ) (V : σ → ℤ → ℕ → E →L[ℝ] E)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  pin : X →L[ℝ] E
  injective : Function.Injective pin
  solve : ∀ s, ℤ → Source X E (K s) →L[ℝ] E
  limit : ∀ x j, Tendsto (fun s => solve s j (x,0)) l (𝓝 (pin x))
  ρ : ℝ
  positive : 0 < ρ
  t : ℝ
  rate : t ∈ Set.Ico (0 : ℝ) 1
  bound : ∀ γ ∈ Set.Ioo (0 : ℝ) ρ, ∃ B > (0 : ℝ), ∀ᶠ s in l,
    ∀ f : Source X E (K s), let H := B * ‖tilt X E (interval (K s)) (-γ) f‖
    (∀ j, ‖solve s j f‖ ≤ H * discount γ j) ∧
    ∀ j ∈ interval (K s),
      ‖solve s j f - (∑ k ∈ range (j+K s).toNat, V s j k (solve s (j-1-k) f)) -
        input X E (K s) j f‖ ≤ H * discount γ (-(K s : ℤ)) * t ^ (j+K s).toNat

theorem window [CompleteSpace E] [CompleteSpace X] (h : Right M)
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hc : 0 < c)
    (ht : ‖remainder T F R‖ ≤ t) (hu : t < 1) (hv : Moving l K V (kernel T F R) c L) :
    ∃ d : Window l K V X, d.pin = R.comp M.anchor ∧ d.t = t := by
  have hpos := lt_min hρ hc
  refine ⟨⟨R.comp M.anchor,?_,fun s => response M F R (V s) (K s),?_,
    min ρ c,hpos,t,⟨(norm_nonneg _).trans ht,hu⟩,?_⟩,rfl,rfl⟩
  · intro x y he
    apply sub_eq_zero.mp
    by_contra hne
    apply separates h (ht.trans_lt hu) hne
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr he
  · obtain ⟨γ,hγ,hγ'⟩ := exists_between hpos
    exact response_limit M hv hγ (hγ'.trans_le (min_le_left _ _)) hC
      (hγ'.trans_le (min_le_right _ _))
  rintro γ ⟨hγ,hγ'⟩
  have h₁ := hγ'.trans_le (min_le_left _ _)
  have h₂ := hγ'.trans_le (min_le_right _ _)
  refine ⟨2 * coeffCost γ ρ C P F R,mul_pos two_pos (coeffCost_pos hγ h₁ hC),?_⟩
  filter_upwards [eventually_near M hv hγ h₁ hC h₂] with s hs f
  exact ⟨response_bound hγ h₁ hC hs f,fun _ hj => defect_bound h hγ h₁ hC ht hs f hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
