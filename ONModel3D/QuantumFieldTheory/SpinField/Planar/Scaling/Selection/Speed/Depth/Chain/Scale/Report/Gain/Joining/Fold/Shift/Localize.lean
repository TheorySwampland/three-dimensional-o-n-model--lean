module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Coefficient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the same exponential saving for either moment needed at the full curtain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {s k r n N M : ℕ} {v : Site} {d D c B δ : ℝ} {H : ℕ → Layers A}

open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop atSite Sees chart localChart table_crop add_inside neg_inside)
open Chain.Scale.Report.Gain (ReadsOn)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)

local notation "τ" => StatisticalMechanics.move


def Narrow (N : ℕ) (F : Word A M → Direction) :=
  ∀ y z, (∀ i : ↥(box M), i.val ∈ box (2*N+1) → y i = z i) → F y = F z

def drift (N k : ℕ) (B c D : ℝ) :=
  (k+1:ℝ)*(Exterior.charge B * D^2 * exp (-(c/32*(N:ℝ))))

variable {hq : ∀ S y, 0 < entries q S y}
    {h : τ v (box (4*N)) ⊆ box M} {F : Word A M → Direction}

theorem Screen.localize (hs : Screen q hq c B) (hc : 0 < c) (hB : 0 ≤ B)
    (hn : 32 ≤ N) (hm : 32*N ≤ M) (hv : ‖v‖ ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 16) (hD : 1 ≤ D)
    (hf : BoundedJet (table q hq (box M)) k (2*r) D F)
    (hl : Narrow N F) :
    BoundedJet (table q hq (box M)) k r (drift N k B c D)
      (gap (table q hq (box M)) (Lattice.curtain N ∘ crop h) (band N v) F) := by
  have hp := Exterior.charge_pos hB
  refine Marginal.Correction.stack hr (by positivity) ?_
  intro i hi
  have h₀ : box (4*N-1) ⊆ box M := box_subset (by omega)
  have ht : Sees (chart (Exterior.mask (τ v (box (N/2)))))
      (Lattice.curtain N ∘ (crop h : Word A M → _)) := fun x y e => sees_curtain x y e
  have hy := Exterior.price (hs N M hn hm v hv h₀) hr hB hD (price_at hf hi)
    (fun y z e => congrArg (coeff i) (hl y z e)) ht (sees_local hn hv h₀)
  simp only [gap,map_sub,coefficient]
  refine hy.mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (by positivity))
  have h₁ : c/32 ≤ c/(r:ℝ)/2 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hc.le (by positivity)
      (by have : (r:ℝ) ≤ 16 := by exact_mod_cast hr'
          linarith)
  exact mul_le_mul h₁ (by exact_mod_cast (show N ≤ 4*N-1 by omega))
    (Nat.cast_nonneg _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
