module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Square
import Mathlib.Tactic.Positivity

/-! A reference normalization is paid by one bounded test on the two actual sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index axis Sensed)
open Expense (pointKernel)
open Layout (budget)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j k : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark}
    {mark : Fin 2 → A → ℝ}
    (h : Expense.Record K g j w) (i : Index w)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s s' : ℕ} {x x' : X} {n : ℤ}
    {p : Read.Budget k}
local notation "Y" => Entry.thin m g j
local notation "S" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "a" => w.get i

local notation "T" => Survey.panel K Y mark w

def test (mark : Fin 2 → A → ℝ) (z : A × A) := mark 0 z.1 * mark 0 z.2

omit [Fintype A] in
theorem bounded (hm : ∀ b y, |mark b y| ≤ p.Z) (z : A × A) : |test mark z| ≤ p.Z^2 := by
  rw [test,abs_mul,pow_two]
  exact mul_le_mul (hm ..) (hm ..) (abs_nonneg _) p.lower.le

variable (hb : Baseline U s n) (hc : Consistent U s n)
local notation "Q" => table hb S x
local notation "R" => reference K g j w i
local notation "v" => Profile.test U s n (Leaf.pair K Y mark (w.get i)) x

include hc in
theorem raw :
    (Q).law (report R (fun z => C (test mark z))) = v := by
  rw [Leaf.pair_reference K Y mark w hc i,← table_raw hb]
  let z : ↥S := ⟨0,Survey.included K Y w i (by simp [Survey.support])⟩
  let y : ↥S := ⟨axis (w.get i).2.1,Survey.included K Y w i (by simp [Survey.support])⟩
  let f := fun u => C (mark 0 u)
  have he : report R (fun b => C (test mark b)) =
      report (pointKernel A z) f * report (pointKernel A y) f := by
    rw [report_mul]
    simp only [test,map_mul]
    rfl
  rw [he]
  refine congrArg (Q).law ?_
  funext o
  rw [Pi.mul_apply,Expense.point_report,Expense.point_report]
  exact (map_mul C _ _).symm

include hc in
theorem cost (hm : ∀ b y, |mark b y| ≤ p.Z)
    (hR : (Q).Faithful R k p.radius (1/2) p.η) :
    testNorm k p.radius (v) ≤ p.M := by
  rw [← raw i hb hc]
  exact (Read.norm_bound hR (by norm_num) p.cheap (sq_nonneg _) (bounded hm)).trans p.price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark
end
