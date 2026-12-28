module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Wired

/-! A single geometric separation works on all hot and critical
rows. It is selected using only the exterior comparison, before the
charge history is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open StatisticalMechanics.PhaseDiagram NonGaussian
open Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length

def MirrorClock (ρ F K C U : ℝ) : Prop :=
  ∀ (β : Band) (t : ℕ), 1 ≤ t →
    Charge.Regular (amplitude (XY.freeState β)) (-ρ) F t →
    ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
      {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I} {z : Site},
      0 ≤ q → q ≤ 1 → Mirrored (XY.freeState β) G q P z t ρ K C →
      Timed G q P β z t 1 U

theorem wired (ht : Current.BoundedTwist)
    (h : ∀ {ρ F K C : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ F → 1 ≤ K → 1 ≤ C →
      ∃ V > (0:ℝ), MirrorClock ρ F K C V) :
    ∃ l₀, ∀ {ρ F : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ F →
      ∃ V > (0:ℝ), ∃ L₀, Wired l₀ L₀ ρ F V := by
  obtain ⟨l₀,_,L₀,_,C,hC,hcopy⟩ := mirrored ht
  refine ⟨l₀,?_⟩
  intro ρ F hρ hh hF
  obtain ⟨K,hK,hM⟩ := hcopy hρ hh
  obtain ⟨V,hV,hv⟩ := h hρ hh hF hK hC
  refine ⟨V,hV,L₀,?_⟩
  intro β n j _ hp hr N l L hl hL hs R hR S G w f hf hm z hz q hn hu hc hfull
  have h₀ : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  exact hv β _ h₀ hr hn hu (hM β n hp _ h₀ N l L hl hL hs R hR S w f hf
    hf.located hm z hz q hn hu hc hfull)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
end
