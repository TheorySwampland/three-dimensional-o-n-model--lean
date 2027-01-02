module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Vacuum.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Repeat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Circle.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sweep.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! When the relative thickness is small, compare to the same
short sweep inside every translated angular panel. The circular
endpoints and total sweep use constants fixed before the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Vacuum

open Real Set
open scoped ENNReal

variable {u d t y w C B ε η : ℝ}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Twist.Fan (Strip Step Panel radius point angle)
open Read.Dyadic (Detects)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {k n N j : ℕ} {p q c R : ℝ}

local notation "M" => planeNet G.net

theorem thin (hm : Seamless M) (hΩ : ‖G.vacuum‖ = 1)
    (hd : Cell.Dilates G) (hv : Detects M G.vacuum) (hr : Rim.Small G) :
    ∃ ε η B : ℝ, 0 < ε ∧ 0 < η ∧ 0 < B ∧
      ∀ {p q u R y : ℝ} {k n j : ℕ},
      Panel p q u (angle k n j) (Fan.width k n) (Fan.window k R n j)
        (Fan.parent (Fan.window k R) n j) →
      Fan.width k n ≤ ε → y ∈ Ioc (0:ℝ) 1 → y < η → u ≤ Fan.width k n * y^8 →
      Circle.vacuum M G.vacuum p q R k n j (B * Log.loss u 30 * y) := by
  obtain ⟨δ,D,hδ,hD,ha⟩ := Sweep.rate hr
  obtain ⟨η,hη,hh⟩ := choose hδ
  obtain ⟨ε,C,hε,hC,hb⟩ := Sweep.budget hm hΩ hv
  refine ⟨min ε (1/10000),η,16*C+64*D,by positivity,hη,by positivity,?_⟩
  intro p q u R y k n j h hw hy hl hu
  have hp := h.toStep.pos
  obtain ⟨h₁,h₂,h₃⟩ := hh hy.1 hl hp hu
  obtain ⟨r,hs⟩ := Patch.select (point (angle k n j)) hp
  have hf := Patch.repeat_bound hm hd (UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ) ha h
    (le_min_iff.mp hw).2 h₁ h₂ h₃ hs
  have ht := h.positive
  have hi := hb (Fan.unit (angle k n j)) ht (show u ≤ Fan.width k n*y^2 by linarith only [ht,h₁])
    (by linarith only [h₂,h₁,ht]) (le_min_iff.mp hw).1
    (show 2*(Fan.width k n*y^2) ≤ r by linarith only [hs.lower,h₂,hp])
    (by linarith only [hs.upper,hp])
  exact hf.trans ((add_le_add (mul_le_mul_of_nonneg_left hi bot_le) le_rfl).trans
    (combined hp hy hu ht hC.le hD.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Vacuum
end
