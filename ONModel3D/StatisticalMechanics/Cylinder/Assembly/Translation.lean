module

public import ONModel3D.StatisticalMechanics.Cylinder.Assembly.Trace
public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Local.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Zoom.Result

/-! Integrate out the first direction, then use the uniform Gaussian rotation formula on the oscillator characters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly

open Filter MeasureTheory

variable {N : ℕ+} {β ρ ε : ℝ} {r : ℕ}

/-- The geometric part of the trace comparison does not depend on a degree bound. -/
theorem spherical_average (hβ : 0 ≤ β) (hρ : 0 < ρ) (hr : 0 < r)
    (ha : Shape.Asymptotic N β ρ) (hd : Separation.Tail N β r) (hi : Local.Input N β ρ r)
    (hε : 0 < ε) :
    ∀ᶠ L in Shape.widths, ∀ (d : ℕ+) (R : Action N d), IsType R → ∀ y : Square L,
      ‖Projected.F β (Vacuum.lead N L β) R (r * L.val / 2) y -
        ∫ a, Model.G R r y a ∂Rotor.law N r ρ‖ < ε := by
  obtain ⟨C,hC,b,hb,hdecay⟩ := Affinity.damping hd
  let J := max C (Real.exp (Shape.d N * Shape.B r))
  have hJ : 0 < J := hC.trans_le (le_max_left _ _)
  obtain ⟨M,hM,δ,hδ,hzoom⟩ := Zoom.transfer hρ hr ha hJ hb hε
  filter_upwards [Shape.even, hdecay, hzoom, Local.transfer hβ hρ hr hi hM hδ]
    with L hL hsep hz hlocal d R hR y
  change ‖Projected.F β (Vacuum.lead N L β) R (Affinity.half L r) y - _‖ < ε
  rw [Affinity.projection hβ hL hr hR y]
  refine hz _ _ (Affinity.measurable_spherical β hR r y)
    (Model.continuous_G hR hr y).stronglyMeasurable ?_ ?_ ?_
  · intro s
    exact (hsep d R hR y s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le)
  · exact fun a => (Model.bound_G hR hr y a).trans (le_max_right _ _)
  · intro a h
    rw [Affinity.at_turn β hR r y a]
    exact (hlocal a h d R hR y).le

theorem translation (hβ : 0 ≤ β) (hρ : 0 < ρ) (ha : Shape.Asymptotic N β ρ)
    (hd : ∀ r : ℕ, 0 < r → Separation.Tail N β r)
    (hi : ∀ r : ℕ, 0 < r → Local.Input N β ρ r) :
    Translation N β ρ := by
  intro D hD r hr ε hε
  rw [← Shape.eventually_width]
  have hh := half_pos hε
  filter_upwards [spherical_average hβ hρ hr ha (hd r hr) (hi r hr) hh,
    (Model.limit N hρ hr hD hh).filter_mono Shape.widths_le]
    with L h₁ h₂ d R hR hdeg c hc y
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ a, Model.G R r y a ∂Rotor.law N r ρ) _).trans_lt
    ((add_lt_add (h₁ d R hR y) (h₂ d R hR hdeg c hc y)).trans_eq (add_halves ε))

theorem of_affinity (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (ha : Shape.Asymptotic N β ρ)
    (hd : ∀ r : ℕ, 0 < r → Separation.Tail N β r)
    (hi : ∀ r : ℕ, 0 < r → Local.Input N β ρ r) :
    HasOscillatorSpectrum N β ρ (fun L => Vacuum.lead N L β) :=
  of_translation hN hβ hρ (translation hβ hρ ha hd hi)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly
end
