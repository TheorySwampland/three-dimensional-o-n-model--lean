module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Grid

/-! Restore the finite covariance from all translates. Only the coefficients of the vacuum response through the required order enter the calculation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover

open Filter Finset Reference Actual Actual.Ancestor
open PowerSeries (coeff)
open WordJet (Direction)
open Meet.Reading (project positive)
open Recovery.Letter (Word)
open Actual.Jet (Laws)
open Actual.Ancestor.Advance (panel_read)
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {S : ℕ → ℕ} {n H N j k : ℕ} {E : Finset Site}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F T : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ)
local notation "read" => panel_read hκ hq F s x i
local notation "C₀" => PowerSeries.C

theorem packet (hN : N+j^2 ≤ H) (hH : H ≤ S s)
    (f : Reverse.Test A H) (v : Word A (j^2) → Direction) :
    Insert.pair (read hH) f (Spread.packet hN v) =
      ∑ c : ↥(box N), Insert.pair (read hH) f (v ∘ crop (move_inside c.property hN)) := by
  have h := Insert.pair_sum (fun _ : ↥(box N) => (1:ℝ))
    (Update.average (positive (hq s i) hκ) (S s)) (fun r => F s x r i) hH f
    (fun c => v ∘ crop (move_inside c.property hN)) (Spread.packet hN v)
    (fun _ => by simp only [Spread.packet,map_one,one_mul,Function.comp_apply])
  simpa only [map_one,one_mul] using! h

theorem covariance (hf : ∀ d < k, F s x d i 1 = 0)
    (hn : n ≤ H) (hH : H ≤ S s) (f : Reverse.Test A n) (v : Word A H → Direction) :
    coeff k (Insert.pair (read hH) (Reverse.lift hn f) v) =
      coeff k (read hH (v * Potential.Posterior.crop hn (fun a => C₀ (f a))) -
        read (hn.trans hH) (fun a => C₀ (f a)) * read hH v) := by
  have h₁ (r : ℕ) (hr : r ≤ k) : coeff r (read hH (fun _ => 1)) = coeff r 1 :=
    Terminal.panel_constant hκ hq F s x i (fun d hd => hf d (hd.trans_le hr)) hH 1
  rw [Insert.pair,map_sub,map_sub,mul_comm _ (read hH (fun _ => 1)),
    Terminal.product_congr h₁,one_mul,mul_comm (read hH v)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover
end
