module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Recursion

/-! Both the energy-three fixed point and the observation by an
arbitrary linked exterior use one weighted marked recurrence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Filter Module
open Letter.Period Letter.Period.Magnetic.Germ
open Slot (Placement Room Local)
open Slot.Grid (vector block sample_block)
open Mark (Trace Bridge Linked panel gram observe Atom)
open scoped Topology Classical Matrix

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V} {u : Wide} {q : ℝ} (d : s.PeriodData)
    (h : Room F q u (F.ratio.val^3)) (p : Placement F q)
    (S : (τ → ℝ) →L[ℝ] κ → ℝ) {P : (κ → ℝ) →L[ℝ] τ → ℝ}
    {x : (ι → ℝ) → Table.Map F.Tone} (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o u.width)
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (hp : F.Paid N F.bound)

local notation "Q₀" => Separated.Quotient Z M
local notation "t" => Trace.jet Z M

include d h hx hx₀ hp

set_option maxHeartbeats 1100000 in
theorem edge_sum {L : Mark.Space Q₀ →ₗ[Q₀] Q₀} {D : Module.End Q₀ (κ → Q₀)}
    {hd : ∀ y, gram (J := Separated.Quotient Z M) F L (D y) = y} {O : Family} {U : Local F q → Mark.Space Q₀}
    {φ : Mark.Space Q₀ →ₗ[Q₀] Q₀}
    (g : Linked (J := Separated.Quotient Z M) L p (panel (J := Separated.Quotient Z M) F L D hd) ((t).diagram o u x) U O φ)
    (j : Fin r) (μ : Dual ℝ Q₀) :
    let a := weightedPanel (R := Separated.Quotient Z M) (panel (J := Separated.Quotient Z M) F L D hd) (F.ratio.val^3)
    HasSum (fun n => μ (a.edge φ n (D (baseAt s u S x Z M n j))))
      (μ (sample Z M (fun z => observe h o x O z (localColumn s h p S (x z) (Pi.single j 1))))) := by
  intro a
  have hc := Chart.analytic_comp (analyticAt_const (v := p.column u))
    ((lift_analytic s u S).comp_of_eq hx hx₀)
  have hT := (Slot.pairing_analytic h.fit.one h.upper u O o _).comp hx
  have h₀ : |(1/2:ℝ)| * ‖(power s u ∘ x) 0‖ < 1 := by
    rw [Function.comp_apply,hx₀]
    exact power_small u d
  refine (sample_arms h Z M hc ((power_analytic u d).comp_of_eq hx hx₀) h₀ hT
    (Pi.single j 1) μ).congr_fun fun n => ?_
  let b : Atom ι F q := ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
  let A := (h.advance n).comp (p.column u)
  let T := fun z => (observe h o x O z).comp A
  have he : Slot.Grid.form Z M T = a.edge φ n :=
    congrArg (fun R => R.edge n) (b.record (J := Separated.Quotient Z M) h p o t hp hx hx₀ O g)
  have ht : AnalyticAt ℝ T 0 := Chart.analytic_comp hT analyticAt_const
  have hr := Slot.Grid.sample_form Z M ht (input_analytic S d hx hx₀ n j)
  rw [he,input_read S Z M d hx hx₀ hp g.bridge] at hr
  exact congrArg μ hr.symm

set_option maxHeartbeats 1100000 in
theorem fixed_sum {L : Mark.Space Q₀ →ₗ[Q₀] Q₀} {D : Module.End Q₀ (κ → Q₀)}
    {hd : ∀ y, gram (J := Separated.Quotient Z M) F L (D y) = y} {O : Family} {U : Local F q → Mark.Space Q₀}
    {φ : Mark.Space Q₀ →ₗ[Q₀] Q₀}
    (g : Linked (J := Separated.Quotient Z M) L p (panel (J := Separated.Quotient Z M) F L D hd) ((t).diagram o u x) U O φ)
    (hP : s.fold = Frame.array P) (hS : s.spread = Frame.array S)
    (i : τ) (j : Fin r) (μ : Dual ℝ Q₀) :
    let a := weightedPanel (R := Separated.Quotient Z M) (panel (J := Separated.Quotient Z M) F L D hd) (F.ratio.val^3)
    HasSum (fun n => μ ((realArray Z M P *ᵥ (a.step n (D (baseAt s u S x Z M n j)))) i))
      (μ (array Z M (solution s u ∘ x) i j)) := by
  intro a
  rw [array_read]
  refine (recurrence d Z M hP hS hx hx₀ i j μ).congr_fun fun n => ?_
  let b : Atom ι F q := ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
  have he : block Z M (chainStep o u n ∘ x) = a.step n :=
    congrArg (fun R => R.step n) (b.record (J := Separated.Quotient Z M) h p o t hp hx hx₀ O g)
  have ht := (step_analytic o u n).comp_of_eq hx hx₀
  have hy := input_analytic S d hx hx₀ n j
  have hr := real_apply Z M P (analytic_apply ht hy)
  rw [sample_block Z M ht hy,he,input_read S Z M d hx hx₀ hp g.bridge] at hr
  exact congrArg μ (congrFun hr.symm i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
