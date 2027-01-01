module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Relocation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A translated coefficient difference acts as a signed density on one reference table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open StatisticalMechanics (moveIndex)
open Chain.Scale.Report.Gain.Carrier.Balance (table_crop crop)
open Reference
open Meet.Taylor (table)
open Word.Survey (Sheet innerSheet)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Finset Site} {v : Site} {N k : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)

theorem read_terms (hq : ∀ S y, 0 < entries q S y) (hh : Homogeneous q)
    (v : Site) (k : ℕ) (f : (↥S → A) → ℝ) :
    Lattice.read U s k x v f =
      (table q hq S).mean (fun y => f y * coeff k (translated q U s x v S y)) := by
  rw [translated_test U s x hq hh v S f (fun z => coeff k z),Law.mean,Lattice.read]
  refine sum_congr rfl fun y _ => ?_
  rw [relative_coeff]
  change _ = entries q (StatisticalMechanics.move v S) y * (_ * (_ / _))
  rw [mul_left_comm, mul_div_cancel₀ _ (hq _ _).ne']

def contrast (q : Letters A) (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)
    (v : Site) (S : Finset Site) (y : ↥S → A) :=
  translated q U s x v S y - translated q U s x 0 S y

theorem w_terms (hq : ∀ S y, 0 < entries q S y) (hh : Homogeneous q)
    (v : Site) (k : ℕ) (f : (↥S → A) → ℝ) :
    Lattice.w U s k x v f =
      (table q hq S).mean (fun y => f y * coeff k (contrast q U s x v S y)) := by
  rw [Lattice.w,read_terms U s x hq hh,read_terms U s x hq hh]
  simp only [contrast,map_sub,mul_sub,Law.mean,sum_sub_distrib]

theorem translated_moment (hq : ∀ S y, 0 < entries q S y) (hh : Homogeneous q)
    (v : Site) (S : Finset Site) (k r : ℕ) :
    (table q hq S).mean (fun y => |coeff k (translated q U s x v S y)|^r) =
      ∑ y, entries q (StatisticalMechanics.move v S) y *
        |U (StatisticalMechanics.move v S) y s k (fun _ => x) / entries q (StatisticalMechanics.move v S) y|^r := by
  have h := translated_test U s x hq hh v S (fun _ => 1) (fun g => |coeff k g|^r)
  simpa only [Law.mean,relative_coeff,one_mul] using! h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
