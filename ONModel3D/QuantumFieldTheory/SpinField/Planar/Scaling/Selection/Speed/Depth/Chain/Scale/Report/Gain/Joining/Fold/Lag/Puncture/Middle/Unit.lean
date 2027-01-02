module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Inner.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Cost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The old divisor is retained. Its scalar term cancels the original reference mass and leaves just the chosen change of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open Real (exp)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j g k s : ℕ} {K : Channel (width m) A} {p : List Signal.Mark}
    {i : Index p} {U : ℤ → Reference.Expansion ℕ A X} {σ W ε γ : ℝ}
    (mark : Fin 2 → A → ℝ) (x : X) (hc : Consistent U s (-(j:ℤ)))
local notation "Y₀" => shell m g (thickness 4 j)
local notation "d₀" => Relay.Positive.divisor mark U s (-(j:ℤ)) x (Prod.fst (Prod.snd (p.get i)))

variable [MeasurableSpace A] {v : Letters A}
    (he : ∀ T, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := T) = Meet.Mixing.mean v T)
local notation "a₀" => Real.sqrt
  (Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) mark p v i)
local notation "H₁" => Inner.height K g j mark p v i σ W

include hc he in
theorem old_unit (hε : 0 < ε)
    (hn : Whitney.Mark.Normal K g j mark p U s x k (Arm.test ε k j) γ)
    (hp : 0 < H₁) :
    testNorm k 1 (C H₁ * d₀) ≤ 2*exp (σ*W)*exp (ε*j) := by
  have hi : coeff 0 (Leaf.normalizer K Y₀ mark U s (-(j:ℤ)) x (p.get i)) = a₀⁻¹ :=
    Leaf.normalizer_index K Y₀ mark x p hc (he _) i
  have h₀ := (hn i).2.1
  rw [Relay.Positive.divisor_eq hc] at hi h₀
  rw [hi] at h₀
  have ht : 0 < a₀ := pos_of_mul_pos_right hp (Real.exp_pos _).le
  refine (TreeJet.scaled ..).trans ?_
  rw [abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left ((Expense.restore hε k j _).trans
    (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le)) hp.le).trans_eq ?_
  change exp (σ*W)*a₀*(exp (ε*j)*(2*a₀⁻¹)) = _
  calc
    _ = 2*exp (σ*W)*exp (ε*j)*(a₀*a₀⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht.ne',mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
