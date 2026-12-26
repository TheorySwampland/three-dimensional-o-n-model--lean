module

public import ONModel3D.StatisticalMechanics.Cylinder.Assembly.Translation
public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Ordinary
public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Result

/-! Reduce all the spectral conclusions to finite-cylinder pressure, moment and weak limit estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly

open Filter

variable {N : ℕ+} {β ρ μ A : ℝ}

theorem of_readings (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hi : Angular.Input N β ρ μ) (hA : Shape.Asymptotic N β ρ)
    (hd : ∀ r : ℕ, 0 < r → Separation.Tail N β r)
    (hw : Truncation.Readings N β ρ A) :
    HasOscillatorSpectrum N β ρ (fun L => Vacuum.lead N L β) :=
  of_affinity hN hβ hρ hA hd
    (fun _ hr => Truncation.local_input hN hβ hρ hμ hi hA hw hr)

theorem of_relative (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hp : Shape.Relative N β ρ) (ht : Shape.Typical N β μ)
    (hj : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in Shape.widths,
      (L.val : ℝ)^2 / Angular.step L * Angular.gap N L β (Angular.step L) ≤
        ((N.val : ℝ)-1) * μ^2 / ρ + ε)
    (hc : ∀ r : ℕ, 0 < r → Concentration.Bulk N β r)
    (hw : Truncation.Readings N β ρ A) :
    HasOscillatorSpectrum N β ρ (fun L => Vacuum.lead N L β) :=
  of_readings hN hβ.le hρ hμ ⟨hp.radius hβ hρ ht,hj⟩ (hp.asymptotic hβ hρ hμ ht)
    (fun r hr => Concentration.tail hβ hr (hc r hr)) hw

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly
end
