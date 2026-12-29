module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Base.Conjugate

/-! Transport of a one-sided change through either local frame.
The right wall uses one horizontal reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

open scoped ComplexConjugate

variable {S : Finset Sweep.Site → ℝ} {p : ℂ → ℂ} {E C D J K : Set ℂ}

structure Pull (S : Finset Sweep.Site → ℝ) (p : ℂ → ℂ) : Prop where
  bounded : ∀ {A : Set ℂ}, Sweep.Window A → Sweep.Window (p ⁻¹' A)
  mean : ∀ {A : Set ℂ}, Sweep.Window A → average S (p ⁻¹' A) = average S A

theorem pull_rigid (ht : TranslationInvariant S) (hp : Front.Rigid p) : Pull S p :=
  ⟨preimage_window hp,fun ha =>
    hp.average ht ha (preimage_window hp ha) (.of_forall fun _ => Iff.rfl)⟩

theorem pull_mirror (ht : TranslationInvariant S) (hf : Inner.FlipInvariant S)
    (hp : ∃ (v : ℂ) (a : Circle), ∀ z, p z = v + rotation a (conj z)) : Pull S p := by
  have h : ∀ {A : Set ℂ}, Sweep.Window A → Sweep.Window (p ⁻¹' A) := by
    obtain ⟨v,a,hp⟩ := hp
    intro A ha
    rw [funext hp]
    exact Flat.Pairing.reflected_window
      (preimage_window (show Front.Rigid (fun z => v + rotation a z) from ⟨v,a,fun _ => rfl⟩) ha)
  exact ⟨h,fun ha => Flat.Pairing.motion_average hf ht hp (h ha) ha
    (.of_forall fun _ => Iff.rfl)⟩

theorem Pull.cost (h : Pull S p) (he : Sweep.Window E) (hc : Sweep.Window C) :
    gain S E C = gain S (p ⁻¹' E) (p ⁻¹' C) := by
  rw [gain,gain,← preimage_union,← preimage_sdiff,h.mean (he.union hc),h.mean (hc.sdiff he)]

theorem Pull.change (h : Pull S p) (he : Sweep.Window E) (hc : Sweep.Window C)
    (hd : Sweep.Window D) (hj : Sweep.Window J) (hk : Sweep.Window K)
    (h₁ : p ⁻¹' C = J) (h₂ : p ⁻¹' D = J ∪ K) (h₃ : Disjoint (p ⁻¹' E) K) :
    gain S E C - gain S E D = debit S (p ⁻¹' E) J K := by
  rw [h.cost he hc,h.cost he hd,h₁,h₂,gain_sub S (h.bounded he) hj hk h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
