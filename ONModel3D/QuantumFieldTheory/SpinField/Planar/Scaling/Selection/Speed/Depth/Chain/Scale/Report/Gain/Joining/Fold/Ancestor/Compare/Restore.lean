module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Settle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The leading-order translated difference is predicted by the ordinary exterior law, up to the previous orders and two centered errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open StatisticalMechanics (move moveIndex)
open Chain.Scale.Report.Gain.Carrier.Balance (table_crop crop)
open Reference
open Meet.Taylor (table)
open Word.Survey (Sheet innerSheet)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Finset Site} {v : Site} {N k : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)

variable {W : Sheet N A → Direction} {R δ D M H : ℝ}

variable {ε : ℝ}

set_option maxHeartbeats 600000 in
theorem actual_restore (hq : ∀ S y, 0 < entries q S y) (hh : Homogeneous q)
    (hR : 0 < R)
    (he : Settles q hq U s k x v N W M) (h₀ : Settles q hq U s k x 0 N W M)
    (hW : ∀ y, constantCoeff (W y) = 1)
    (hw : BoundedJet (table q hq (box (4*N))) k 16 H W)
    (hi : BoundedJet (table q hq (box (4*N))) k 8 H
      (fun y => (project univ (entries q (box (4*N))) (Lattice.curtain N) W y)⁻¹))
    (hd : ∀ j < k, ∀ a : Site, a = v ∨ a = 0 →
      (table q hq (box (4*N))).mean
        (fun y => |coeff j (translated q U s x a (box (4*N)) y)|^2) ≤ D)
    (hl : ∀ j < k, ∀ g : Sheet N A → ℝ, (∀ y, |g y| ≤ 1) →
        |Lattice.w U s j x v g| ≤ δ)
    (hp : (M+M) + loss k R δ (2*(D+D)) (H*1*H) ≤ ε) :
    Lattice.Restores q U s k x v N ε := by
  intro f hf
  rw [w_terms U s x hq hh,w_terms U s x hq hh]
  refine le_trans ?_ hp
  refine kernel_conditional (U := contrast q U s x v (box (4*N))) (f := f ∘ innerSheet N)
    (c := Lattice.curtain N) hR hW (exterior_jet hq hw hi f hf) ?_ ?_
    (paired_center U s x hq he h₀ f hf)
  · intro j hj
    exact contrast_square (hd j hj v (.inl rfl)) (hd j hj 0 (.inr rfl))
  intro j hj g hg
  rw [← w_terms U s x hq hh]
  exact hl j hj g hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
