module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Full

/-! Charging the grouped history by the position rank integral at its auxiliary positions.
No first-coordinate mask is required for the mirror estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Cumulant (Family Reach initial cost)
open Cumulant.Count (position gap)
open Table.Position (energy)

variable [Fintype ι] {y : ι → Site} {M W ρ : ℝ} {J t : ℕ}

/-- Ignore the two optional thickness constraints in the position integral. -/
def debt (W : ℝ) (y : ι → Site) : ℝ :=
  Cumulant.Count.fullEnergy W y

/-- Half the rank exponent per group of endpoints. -/
def price (W : ℝ) (y : ι → Site) : ℝ :=
  Cumulant.Count.fullPrice W y

omit [DecidableEq ι] in
theorem price_pos (W : ℝ) (y : ι → Site) : 0 < price W y := Real.exp_pos _

omit [DecidableEq ι] in
theorem price_sq (W : ℝ) (y : ι → Site) :
    price W y ^ 2 = Real.exp ((1 - 1/10^4) * debt W y) :=
  Cumulant.Count.fullPrice_sq W y

/-- The ordinary family at the auxiliary positions. -/
def auxiliary (M W : ℝ) (y : ι → Site) : Cumulant.Frame ι :=
  Cumulant.Count.fullFrame M W (1/10^6) y

/-- The final level sees distinct positions in every block. -/
def Wide (M : ℝ) (J : ℕ) (y : ι → Site) (D : Finset (Finset (Option ι))) : Prop :=
  1 ≤ J → ∀ C ∈ D, ∃ i j c, some i ∈ C ∧ some j ∈ C ∧ M^J < |(y i c : ℝ) - y j c|

theorem charge (hM : 15 ≤ M) (hd : (Fintype.card ι:ℝ) ≤ M)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (hw : 1 ≤ W) (hj : Levels M W J)
    {D : Finset (Finset (Option ι))} (hD : Family D) (hn : ∀ C ∈ D, none ∉ C)
    (hc : ∀ i, ∃ C ∈ D, some i ∈ C) (hy : Wide M J y D)
    {s : Cumulant.State ι} (hr : Reach (auxiliary M W y) 0 J (initial D) t s) :
    cost M W ρ (1/10^6) J t s ≤ M^(50*Fintype.card ι) * price W y := by
  exact Cumulant.Count.full_cost (x := y) hM hd hρ₀ hρ (by norm_num) le_rfl hw
    (fun _ hl => hj.upper hl (by decide) (by norm_num)) hD hc
    (fun h C hC => (or_iff_right (hn C hC)).mpr (hy h C hC)) hr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
