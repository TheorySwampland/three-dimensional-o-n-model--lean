module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Condition first on the entire exterior of the observation cube, then pay only the tails of the marked inner terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut

open Finset PowerSeries WordJet WordJet.Refine UniqueCFT.Report Reference Marginal
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open Update (Layers)
open Meet.Taylor (table)
open Word.Survey (Sheet)
open Real (exp)
open scoped Classical

variable {A : Type} {k N n r : ℕ} {D δ : ℝ}
    {H : ℕ → Layers A}

def coefficient (k N : ℕ) (D : ℝ) :=
  (mass k N D * residue k N D) *
    (mass k N D * 1 * quotient k N D + mass k N D * 1 * quotient k N D) *
    quotient k N D

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x)

set_option maxHeartbeats 1200000 in
theorem compare (hh : Homogeneous q) (hd : 0 < δ) (hD : 0 < D)
    (h : ∀ i < k, Decays q (order k) δ D (H i)) (N n : ℕ) {f : Word A (4*N) → ℝ}
    (hf : ∀ y, |f y| ≤ 1) :
    let p := table q hq (box (4*N))
    let g := fun y => PowerSeries.C (f y)
    BoundedJet p k 2 (coefficient k N D * exp (-(δ*cap N n)))
      (fun y => conditional p.mass (curtain N) (Marginal.weight H (4*N)) g y -
        conditional p.mass (curtain N) (Shield.density univ (term H N n)) g y) := by
  intro p g
  have h₀ {j : ℕ} := pair (r := j) hq hh hd hD h N n
  have hm := (h₀ (by decide : 0 < 32) (by omega)).2
  have h₁ := (h₀ (by decide : 0 < 16) (by omega)).1
  have h₂ := (h₀ (by positivity : 0 < (k+1)*16) (by omega)).2
  have h₃ := (h₀ (by positivity : 0 < (k+1)*4) (by omega)).1
  have hRestricted (i : ℕ) (hi : i < k) := (h i hi).mono (high k) le_rfl le_rfl
  have he := h₁.product (r := 8) (tiny hq hh hd hD hRestricted N n)
  have hl (x y : Word A (4*N)) (e : curtain N x = curtain N y) :
      Shield.tilt (outside H N x) = Shield.tilt (outside H N y) :=
    congrArg Shield.tilt (same H N x y e)
  have hb : BoundedJet p k 8
      (mass k N D * (residue k N D * exp (-(δ*cap N n))))
      (fun x => Marginal.weight H (4*N) x -
        Shield.density univ (term H N n) x * Shield.tilt (outside H N x)) := by
    simp only [split]
    exact he
  refine (change p (weight_one H (4*N)) (density_one H N n) hl hb hm
    (fun a => Correction.project_inverse a (by decide : 0 < 16) (density_one H N n) h₂)
    (Correction.project_inverse _ (by decide : 0 < 4) (weight_one H (4*N)) h₃)
    (unit_bound p _ _ hf)).mono ?_
  exact le_of_eq (by unfold coefficient quotient; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
