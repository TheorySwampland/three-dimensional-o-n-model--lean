module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Residual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Move the whole box while testing its exterior. The common density depends on positions measured from the translated center. -/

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

def Settles (q : Letters A) (hq : ∀ S y, 0 < entries q S y)
    (U : Reference.Expansion ℕ A X) (s k : ℕ) (x : X) (v : Site) (N : ℕ)
    (W : Sheet N A → Direction) (M : ℝ) : Prop :=
  ∀ f : (↥(box (2*N)) → A) → ℝ, (∀ y, |f y| ≤ 1) →
    let p := table q hq (box (4*N))
    let V := translated q U s x v (box (4*N))
    |coeff k (reading p V (centeredTest p (Lattice.curtain N) W
        (fun y => C (f (innerSheet N y)))))| ≤ M

theorem two_measures {Ω : Type} [Fintype Ω] (p : Law Ω) (V Z g : Ω → Direction) :
    reading p (fun y => V y-Z y) g = reading p V g - reading p Z g := by
  simp only [reading,average,sub_mul,mul_sub,sum_sub_distrib]

theorem paired_center (hq : ∀ S y, 0 < entries q S y)
    (he : Settles q hq U s k x v N W M) (h₀ : Settles q hq U s k x 0 N W M)
    (f : (↥(box (2*N)) → A) → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    let p := table q hq (box (4*N))
    let V := contrast q U s x v (box (4*N))
    |coeff k (reading p V (centeredTest p (Lattice.curtain N) W
        (fun y => C (f (innerSheet N y)))))| ≤ M + M := by
  intro p V
  unfold V contrast
  rw [two_measures,map_sub]
  exact (abs_sub _ _).trans (add_le_add (he f hf) (h₀ f hf))

theorem exterior_jet (hq : ∀ S y, 0 < entries q S y)
    (hw : BoundedJet (table q hq (box (4*N))) k 16 H W)
    (hi : BoundedJet (table q hq (box (4*N))) k 8 H
      (fun y => (project univ (entries q (box (4*N))) (Lattice.curtain N) W y)⁻¹))
    (f : (↥(box (2*N)) → A) → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    BoundedJet (table q hq (box (4*N))) k 4 (H*1*H)
      (conditional (entries q (box (4*N))) (Lattice.curtain N) W
        (fun y => C (f (innerSheet N y)))) :=
  conditional_gross (Lattice.curtain N) hw hi
    (unit_bound _ _ _ (u := f ∘ innerSheet N) fun y => hf (innerSheet N y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
