module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Mark.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the two local prices into the chosen reserve, with a common error for the entire tree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical
namespace Mark

variable {A I J κ α ι : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ]
    {S : Finset Site} {k n : ℕ} {r q δ γ ε η M M₀ K H B W V ξ : ℝ}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {P : Kernel (↥S → A) I}
    {D : Scalar.Charge I} {E : Scalar.Charge J}
    {f : I → Direction} {U Z : Set Site}
    {X : α → (↥S → A) → Direction} {g : Cut.Slot α ι → Direction}
    {L R : κ → Menu (↥S → A)}
    {G : κ → κ → ℝ} {F : Cut.Program α ι} {Y : Cut.Wall α ι κ}
variable {a : Arm.Rate} {M' L₀ G₀ ε₀ β σ z R₀ : ℝ}
    (h : Reading Q T P k r δ γ ε η K H Z U X g Y G L R)
    (ht : Tuning M₀ M H K δ γ ε) (he : 0 ≤ η)
    (d : Link Q T P k n r η B V M₀ Z X g Y F D E f)
    (hp : Reserve q M' a L₀ G₀ ε₀ β σ)
    (hE : E.Domination M)
local notation "Y₀" => allowance η H K V B n
local notation "z₀" => output Q T P k r δ γ g Y F L f

include h ht he d hp hE

theorem first (hm : M*Scalar.entrance κ M ≤ M') (hz : D.mass k r f ≤ z)
    (hr : (1+β)*(M*(Scalar.entrance κ M*Y₀)) ≤ R₀) :
    Start G₀ R₀ z (Scalar.costs E k r β z₀) := by
  have hM := ht.first.trans ht.level
  have hp' := zero_le_one.trans (Scalar.entrance_ge κ hM)
  have ht' := start h ht he d
  rw [mul_add] at ht'
  have hs := Scalar.start hp ((D.mass_pos ..).trans hz)
    (mul_nonneg hp' (paid ht he d)) hE hM hp' hm
    (ht'.trans (add_le_add (mul_le_mul_of_nonneg_left hz hp') le_rfl))
  exact ⟨hs.1.trans (add_le_add le_rfl hr),hs.2.trans (add_le_add le_rfl hr)⟩

theorem later (hm : M ≤ M') (hδ : M*(Scalar.price κ M*δ) ≤ σ)
    (hs : Scalar.Step D E q M ξ
      (Scalar.sweep Q T P G (fun i => (L i).real Q T) (fun i => (R i).row Q P)))
    (hξ : 0 ≤ ξ)
    (hr : (1+β)*(((k:ℝ)+1)*(ξ*B^n)+M*(Scalar.price κ M * Y₀)) ≤ R₀) :
    Next a.q G₀ ε₀ R₀ (Scalar.costs D k r β f) (Scalar.costs E k r β z₀) := by
  let w := ((k:ℝ)+1)*(ξ*B^n)+M*(Scalar.price κ M * Y₀)
  have hv := ((travel h ht he d hE hs).raise hδ le_rfl)
  have hM := zero_le_one.trans (ht.first.trans ht.level)
  have hv' : Scalar.Travel D E q M' σ w k r f z₀ :=
    ⟨hv.local_price.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hm (add_nonneg (D.near_pos ..) (D.far_pos ..))) le_rfl) le_rfl),
      hv.inner_price.trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hm (D.far_pos ..)) le_rfl) le_rfl),hv.outer_price⟩
  have hw : 0 ≤ w := by
    have hb := d.rate
    have hy := paid ht he d
    have hh := Scalar.price_pos κ hM
    unfold w
    positivity
  have hh := Scalar.next_step hp hv' hw
  exact ⟨hh.1.trans (add_le_add le_rfl hr),hh.2.trans (add_le_add le_rfl hr)⟩

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
