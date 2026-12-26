module

public import ONModel3D.StatisticalMechanics.Cylinder.Assembly.Spectrum
public import ONModel3D.StatisticalMechanics.Cylinder.Projected.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Finite

/-! Use the exact character projection at finite width before passing to a momentum block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly

open Filter

variable {N : ℕ+} {β ρ : ℝ}

/-- Translation is left free before applying the finite Fourier coefficient. -/
def Translation (N : ℕ+) (β ρ : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ L : ℕ+ in atTop, Even L.val →
      ∀ (d : ℕ+) (R : Action N d), IsType R → DegreeLE R (D * Real.sqrt L.val) →
        ∀ c : ℝ, HasCasimir R c → ∀ y : Square L,
          ‖Projected.F β (Vacuum.lead N L β) R (r * L.val / 2) y -
            (Real.exp (-(r : ℝ) * shift ρ c L) : ℂ) * Energy.translated R r y‖ < ε

theorem heat_of_translation (hβ : 0 ≤ β) (hρ : 0 < ρ) (h : Translation N β ρ) :
    Heat N β ρ := by
  intro D hD r hr ε hε
  have hh := half_pos hε
  filter_upwards [h D hD r hr _ hh, (Energy.alias_zero N).eventually (gt_mem_nhds hh)]
    with L hm ht he d R hR hd c hc p hp
  have hvac := Vacuum.vacuum N L β
  have hs : 0 ≤ shift ρ c L :=
    div_nonneg (Casimir.nonneg hR hc) (by positivity)
  exact Energy.trace hR hp hr hs ht (hm he d R hR hd c hc)
    (Copy.finite_singleton β hvac.1.ne' L R p) (Projected.result hβ hvac he hR hr p)

theorem of_translation (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (h : Translation N β ρ) :
    HasOscillatorSpectrum N β ρ (fun L => Vacuum.lead N L β) :=
  spectrum hN hβ hρ (heat_of_translation hβ hρ h)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly
end
