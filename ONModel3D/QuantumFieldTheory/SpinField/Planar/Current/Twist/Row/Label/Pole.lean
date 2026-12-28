module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile

/-! A single anchor bound is tested at both positions of a
split pair. It is inherited by each depleted graph after removal
of the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram Decay.Radial
open Jump (tile guide guide_pos)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Arrival (four)
open Weak (ghost)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}
    {A b h β : ℝ} {s t L : ℕ}

def Anchor (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    (β A b : ℝ) (s t L : ℕ) : Prop :=
  ∀ z ∈ box (2*s), ∀ v ∈ box (3*s), L*t ≤ rad (v-z) →
    ∀ i ∈ tile t z, ∀ w ∈ tile t z, w-i ∉ box (t/2) →
      four G (P v) (P w) (P i) (P i) q ≤ A*b*guide β z v

theorem Anchor.mono (ha : Anchor G q P β A b s t L) {r : I → ℝ} (hr : r ≤ q) :
    Anchor G r P β A b s t L := by
  intro z hz v hv hD i hi w hw hgap
  exact (Sector.residual_mono G hr _ _).trans (ha z hz v hv hD i hi w hw hgap)

theorem Anchor.erase (ha : Anchor G q P β A b s t L)
    (S : Finset I) (hh : 0 ≤ h) {r : Option I → ℝ} (hr : r none = 0)
    (he : r ∘ some ≤ q) :
    Anchor (ghost G S hh) r (some ∘ P) β A b s t L := by
  intro z hz v hv hD i hi w hw hgap
  simp only [Function.comp_apply, erase_four G S hh hr]
  exact (ha.mono he) z hz v hv hD i hi w hw hgap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
