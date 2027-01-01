module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Exposure
import Mathlib.Tactic.Ring

/-! Transfer a local root pair to a full spherical row with separate incoming and outgoing price conversions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Real (exp)
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η a : Wide} {s t : ℝ}

variable {V : ℝ → Label I Z → Graph → ℝ} {k : Graph → ℝ}
    {R : ℝ → Table.Map (State I Z M n)}

open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Transfer (Values RootPair)
open Precision.Seed (Bare)

variable {κ' : Type} {G : Frame κ'} {u r c : ℝ} {X : Finset Site} {β γ : Wide}

variable (φ : Tile G u r X → State I Z M n)
    (b ℓ : Tile G u r X → ℝ)
    (hφ : Measurable φ) (hb : Measurable b) {C : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ y, |b y| ≤ C)

variable {w : State I Z M n} {v : Fiber G u r X} {ρ σ ξ B : ℝ} {L : ℝ → ℝ}
    {D : Bare G u r X γ η B}

def position (ρ : ℝ) (D : Bare G u r X γ η B) (β : Wide) (v : Fiber G u r X) (j : ℕ) :=
  ρ • N.push φ b hφ hb hC h₁ (D.run β j v)

theorem position_bound (hβ : γ.val ≤ β.val) (hη : β.val ≤ η.val)
    (j : ℕ) : ‖position φ b hφ hb hC h₁ ρ D β v j‖ ≤
      (|ρ| * C*(X.card + Slot.size G v.val))*B^(j+1) := by
  rw [position,norm_smul,Real.norm_eq_abs]
  have hp := (N.push φ b hφ hb hC h₁).le_of_opNorm_le_of_le
    (N.norm_push_le _ _ _ _ _ _) (D.cost β hβ hη j v)
  exact (mul_le_mul_of_nonneg_left hp (abs_nonneg ρ)).trans_eq (by ring)

theorem position_answers
    (hi : charge a w * ρ = σ * Slot.price G β.val v.val)
    (hs : σ * Acceleration.Start.Transfer.amount c v.val = k w.2.val * ξ)
    (h : ∀ᶠ z : ℝ in 𝓝 0, RootPair D z β c v (output φ b hφ hb hC h₁ R (t+z)) (L (t+z))) :
    Answers (position φ b hφ hb hC h₁ ρ D β v) R (charge a w) (k w.2.val) t
      (fun s => ξ * L s) := by
  filter_upwards [h] with z hz
  unfold RootPair at hz
  have ht := hz.mul_left σ
  rw [← mul_assoc,hs,mul_assoc] at ht
  refine ht.congr_fun fun j => ?_
  simp only [position,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_push,
    output,Function.comp_apply]
  rw [mul_left_comm σ,← mul_assoc σ,← hi,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
