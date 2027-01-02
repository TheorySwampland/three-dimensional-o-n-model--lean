module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
import Mathlib.Tactic.Positivity

/-! The original short insertion and all its marked letters form one sparse observation. No card bound is imposed on the surrounding full lattice box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base

open Filter Finset PowerSeries Reference WordJet
open Real (exp)
open scoped Classical Topology

variable {j K k i s h d n m : ℕ} {M D A₀ ε C₀ : ℝ}
open TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ}
    {L : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {S : Finset Site} {x y : X} {a : Fin 2 → A → ℝ} {u : List Signal.Mark}

theorem sites_card (hj : 3 ≤ j) (hu : u.length ≤ j) :
    (sites j u).card ≤ j^10 := by
  have h₀ : 1 ≤ j := by omega
  have h₁ : 1 ≤ j^2 := one_le_pow₀ h₀
  have h₂ : 2*j^2+1 ≤ j^3 := by
    rw [show j^3 = j*j^2 from (pow_succ' ..)]
    have h := Nat.mul_le_mul_right (j^2) hj
    omega
  have hv : (box (j^2)).card ≤ j^9 := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card,show (9:ℕ) = 3*3 from rfl,pow_mul]
    exact Nat.pow_le_pow_left h₂ _
  have hl : u.length ≤ j^9 := hu.trans (le_self_pow₀ h₀ (by decide))
  refine (card_union_le ..).trans ((Nat.add_le_add hv (card_image_le.trans (show _ ≤ j^9 from ?_))).trans ?_)
  · simpa only [card_univ,Survey.Index,Fintype.card_fin] using hl
  rw [← two_mul,show j^10 = j*j^9 from pow_succ' ..]
  exact Nat.mul_le_mul_right _ (by omega)

theorem pair_card (hj : 2 ≤ j) (d : ℕ) : (pairSites d).card ≤ j^10 := by
  exact (card_le_two ..).trans (hj.trans (le_self_pow₀ (by omega) (by decide)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
