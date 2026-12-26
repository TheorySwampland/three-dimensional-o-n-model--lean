module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Point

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
  energy (Cumulant.Count.rows (fun _ _ => False)) (Cumulant.Count.offset (fun _ _ => False) 0) W (position y)

/-- Half the rank exponent per group of endpoints. -/
def price (W : ℝ) (y : ι → Site) : ℝ :=
  Real.exp ((1 - 1/10^4) * debt W y / 2)

omit [DecidableEq ι] in
theorem price_pos (W : ℝ) (y : ι → Site) : 0 < price W y := Real.exp_pos _

omit [DecidableEq ι] in
theorem price_sq (W : ℝ) (y : ι → Site) :
    price W y ^ 2 = Real.exp ((1 - 1/10^4) * debt W y) := by
  rw [price, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The ordinary family at the auxiliary positions. -/
def auxiliary (M W : ℝ) (y : ι → Site) : Cumulant.Frame ι :=
  ⟨y,fun _ _ => True,fun l => M^l,fun l => Cumulant.Model.Apart y ∅ (gap M W (1/10^6) l)⟩

/-- The final level sees distinct positions in every block. -/
def Wide (M : ℝ) (J : ℕ) (y : ι → Site) (D : Finset (Finset (Option ι))) : Prop :=
  1 ≤ J → ∀ C ∈ D, ∃ i j c, some i ∈ C ∧ some j ∈ C ∧ M^J < |(y i c : ℝ) - y j c|

theorem charge (hM : 15 ≤ M) (hd : (Fintype.card ι:ℝ) ≤ M)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (hw : 1 ≤ W) (hj : Levels M W J)
    {D : Finset (Finset (Option ι))} (hD : Family D) (hn : ∀ C ∈ D, none ∉ C)
    (hc : ∀ i, ∃ C ∈ D, some i ∈ C) (hy : Wide M J y D)
    {s : Cumulant.State ι} (hr : Reach (auxiliary M W y) 0 J (initial D) t s) :
    cost M W ρ (1/10^6) J t s ≤ M^(50*Fintype.card ι) * price W y := by
  have h₁ := Cumulant.Count.cost_energy (K := auxiliary M W y) (mask := fun _ _ => False) (τ := 0) (Λ := 1) hM hd hρ₀ hρ
    (by norm_num) le_rfl hw (fun _ hl => hj.upper hl (by decide) (by norm_num))
    univ (by simp) (by simp) (fun _ _ => trivial) (fun _ => rfl)
    (fun _ _ _ he hf => Cumulant.Count.blocked he hf) hD hn hc hy hr
  have h₂ := mul_nonneg (Real.log_nonneg hj.base.le)
    (mul_nonneg (Cumulant.Count.thin_nonneg (univ : Finset ι))
      (Nat.cast_nonneg (α := ℝ) #{j ∈ Icc 1 J | (1:ℝ) ≤ M^j}))
  have h₃ : 2 * Real.log (cost M W ρ (1/10^6) J t s) ≤
      (1 - 1/10^4) * debt W y + 100 * Fintype.card ι * Real.log M :=
    (le_add_of_nonneg_right h₂).trans h₁
  have hm := zero_lt_one.trans hj.base
  have hc₀ : 0 < cost M W ρ (1/10^6) J t s := by unfold cost; positivity
  rw [← Real.exp_log hc₀, price, ← Real.exp_log (pow_pos hm (50*Fintype.card ι)), ← Real.exp_add,
    Real.log_pow]
  apply Real.exp_le_exp.2
  push_cast
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
