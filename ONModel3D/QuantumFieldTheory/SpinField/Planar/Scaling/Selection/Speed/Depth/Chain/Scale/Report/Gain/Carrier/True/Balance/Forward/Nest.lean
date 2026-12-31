module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place the near and far comparisons on two geometrically nested panels inside a fixed outer window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter Reference
open Real (exp log)
open scoped Classical Topology
open Recovery.Layer.Band.Tree (combine le_combine)
open Meet.Taylor (loss)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update

variable {P : Precision} {s N n I k m a B t j u len card l : ℕ}
    {x y e R d D c C T W σ M L κ b c' C' : ℝ}

theorem forward_layout (hk : 0 < k) (hu : JetBudget P (t+1)) (hw : Within P N)
    (hs : s = N/jetLength (2*t+5)) (h₀ : 16 ≤ s) :
    ∃ n l : ℕ, Layout P k (t+1) s n (8*(2*l)) (3*(2*l)) N ∧ s ≤ l ∧
      64*l ≤ N ∧ N ≤ 128*(2*l) ∧ 7*Ring.radius s (t+1) ≤ 3*(2*l) := by
  let n := 128*Ring.radius (4*s) (t+1)
  let l := 2*Ring.radius (4*n) (t+1)
  have hn : n = 128*Ring.radius (4*s) (t+1) := rfl
  have hl : l = 2*Ring.radius (4*n) (t+1) := rfl
  have h₁ := Ring.radius_le (4*s) (t+1)
  have h₂ := Ring.radius_le (4*n) (t+1)
  have h₃ : Ring.radius s (t+1) ≤ Ring.radius (4*s) (t+1) :=
    Nat.mul_le_mul_left _ (by omega : s ≤ 4*s)
  have he : 64*l = jetLength (2*t+5)*s := by
    rw [hl,hn,jetLength,show 2*t+5+1 = (t+1)+(t+1)+4 by omega,pow_add,pow_add]
    unfold Ring.radius
    ring
  have hlo : 64*l ≤ N := by rw [he,hs]; exact Nat.mul_div_le _ _
  have hhi : N ≤ 128*(2*l) := by
    have hv : N < jetLength (2*t+5)*(s+1) := by
      rw [hs]
      exact Nat.lt_mul_div_succ _ (jetLength_pos _)
    have hw' := Nat.mul_le_mul_left (jetLength (2*t+5)) (by omega : s+1 ≤ s+s)
    rw [mul_add _ s s,← he] at hw'
    omega
  exact ⟨n,l,⟨hk,h₀,by omega,by omega,by omega,by omega,hw,hu.degree _ le_rfl⟩,
    by omega,hlo,hhi,by omega⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
