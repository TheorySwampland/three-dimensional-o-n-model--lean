module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stages
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restrict rectangular differences of the charges before averaging.
A second site outside the new region contributes zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory

variable {U : Type} [Fintype U]

open Real (exp)
variable {N s k : ℕ} {M d D : ℝ} {u v : Site} {W : Finset Site}

def rectangle (H : Finset Site → Finset Site → ℝ) (W : Finset Site) (u v : Site)
    (S T : Finset Site) := insertCost H W u (S ∪ T) - insertCost H W u (insert v (S ∪ T))

def entry (μ ρ : Schedule) (V : Finset Site) (u v : Site)
    (H : Finset Site → Finset Site → ℝ) (W : Finset Site) :=
  μ.mean V u fun S => ρ.mean V v fun T => rectangle H W u v S T

variable {H : Finset Site → Finset Site → ℝ}

theorem Restricted.entry (h : Restricted H) (μ ρ : Schedule) (hw : W ⊆ V)
    (hu : u ∈ W) (hv : v ∈ W) :
    Balance.entry μ ρ V u v H W = μ.cross ρ W u v (H W) := by
  change Balance.entry μ ρ V u v H W = Balance.entry μ ρ W u v H W
  unfold Balance.entry
  rw [← μ.restrict hu hw]
  refine μ.congr (hw hu) fun S _ _ => ?_
  rw [← ρ.restrict hv hw]
  refine ρ.congr (hw hv) fun T _ _ => ?_
  refine congrArg₂ (· - ·) (h.insert u fun i hi => ?_) (h.insert u fun i hi => ?_)
  · simp [hi]
  simp [hi]

theorem Restricted.absent (h : Restricted H) (μ ρ : Schedule) (hu : u ∈ V) (hv : v ∈ V)
    (he : v ∉ W) : Balance.entry μ ρ V u v H W = 0 := by
  rw [Balance.entry,← μ.const hu 0]
  refine μ.congr hu fun S _ _ => ?_
  rw [← ρ.const hv 0]
  refine ρ.congr hv fun T _ _ => sub_eq_zero.mpr (h.insert u fun i hi => ?_)
  simp [show i ≠ v from fun h => he (h ▸ hi)]

theorem LocalEntries.entry {G : Book F C} {p : Law (Word F N)} {K : F → Law C}
    (h : LocalEntries G p K d D) (hD : 0 ≤ D) (hw : Window N s u W)
    (hv : v ∈ box N) (μ ρ : Schedule) :
    (tape p K).mean (fun x =>
      |μ.cross ρ (box N) u v (G (box N) p x (box N)) -
        Balance.entry μ ρ (box N) u v (G (box N) p x) W|) ≤ 2*D*exp (-(d*s)) := by
  have hu := hw.2.2.2.2.1 hw.2.2.2.1
  let f := fun S x => insertion G p (box N) u S x - insertion G p W u S x
  let g := fun S T x => f (S ∪ T) x - f (insert v (S ∪ T)) x
  have he (x : Word (F × C) N) :
      μ.cross ρ (box N) u v (G (box N) p x (box N)) -
        Balance.entry μ ρ (box N) u v (G (box N) p x) W =
      μ.mean (box N) u (fun S => ρ.mean (box N) v (fun T => g S T x)) := by
    unfold Schedule.cross Balance.entry
    rw [← map_sub]
    refine μ.congr hu fun S _ _ => ?_
    rw [Pi.sub_apply,← map_sub]
    refine ρ.congr hv fun T _ _ => ?_
    simp only [Pi.sub_apply,g,f,insertion,rectangle,insertCost]
    ring
  simp only [he]
  refine μ.first hu (by positivity) (fun S x => ρ.mean (box N) v fun T => g S T x)
    fun S => ρ.first hv (by positivity) (g S) fun T => ?_
  refine ((tape p K).mean_mono (fun x => abs_sub (f (S ∪ T) x) (f (insert v (S ∪ T)) x))).trans ?_
  rw [Law.mean_add,two_mul,add_mul]
  exact add_le_add (h hw _) (h hw _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
