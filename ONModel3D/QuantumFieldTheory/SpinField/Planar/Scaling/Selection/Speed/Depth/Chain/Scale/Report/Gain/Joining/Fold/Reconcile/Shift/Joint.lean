module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Estimate

/-! Use the independent kernel of the chosen disjoint calibration rings. The empty word uses the same law and the same depth threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Critical Reference TreeJet WordJet Real Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open TreeJet.Layout (diameter outer)
open Relay.Positive (divisor)
open Survey (extentBox)
open Exchange.Lift (read at_site)
open Exchange.Cost (Rate)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s n₀ k P : ℕ} {ρ : Spacing} {a b : Signal.Mark}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {lab : Fin 2 → A → ℝ} {x : X} {p : Rate k}


variable [Nonempty A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {u v c : ι → Signal.Mark} {hb : Baseline U s (-(j:ℤ))}
    {hc : Meet.Mixing.Interior K}

def rings (m j : ℕ) (ρ : Spacing) (u : ι → Signal.Mark) (i : ι) :=
  Layout.report m j (diameter ρ (u i)) (u i).1

omit [Fintype ι] [DecidableEq ι] [Nonempty A] in
theorem Scene.family (h : Scene m j n₀ ρ u) (hc : Meet.Mixing.Interior K) :
    Entry.Family K j (Entry.cost 1 j) (box (extentBox m j)) Set.univ (rings m j ρ u) := by
  refine ⟨fun i => ((h.place i).position.packet hc).mono (Set.subset_univ _) le_rfl,?_⟩
  intro i l he
  exact Finset.disjoint_coe.mp ((h.apart he).mono
    ((h.place i).position.packet hc).localize ((h.place l).position.packet hc).localize)

theorem Scene.sensed (h : Scene m j n₀ ρ u) (hc : Meet.Mixing.Interior K)
    (hj : 25*width m ≤ j) (hn : Fintype.card ι ≤ j) :
    Survey.Sensed K (j^(Layout.budget m 1)) j (h.family hc).read.prob :=
  Entry.family_sensed (N := 1) le_rfl hj (h.family hc) hn

omit [DecidableEq ι] [Nonempty A] in
theorem direct_word (h : Scene m j n₀ ρ u) (hb : Baseline U s (-(j:ℤ))) (lab : Fin 2 → A → ℝ)
    (x : X) :
    (table hb (box (extentBox m j)) x).law (∏ i, report (Expense.pointKernel A ⟨(u i).1,(h.place i).position.point⟩)
      (direct lab U s j x (u i))) =
      raw lab U s j x u (fun i => (h.place i).position.point) := by
  rw [raw_table hb]
  refine congrArg _ (funext fun y => ?_)
  simp only [word,Finset.prod_apply,Expense.point_report]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4500 in
set_option synthInstance.maxSize 1024 in
theorem Calibrated.compare :
    Calibrated (j := j) hc hb lab x p n₀ P ρ →
    25*width m ≤ j → Fintype.card ι ≤ j → Fintype.card ι ≤ P →
    ∀ hu : Scene m j n₀ ρ u, ∀ hv : ∀ i, Parent m (u i) (v i),
    testNorm k 1 (raw lab U s j x u (fun i => (hu.place i).position.point) -
      (table hb (box (extentBox m j)) x).law (∏ i, report
        (Entry.sample K (0,{(v i).1}) (((hu.place i).at_parent (hv i)).actual hc).letter.within)
        (previous lab U s j x (v i)))) ≤ exp (-(p.decay/2)*j) := by
  intro h hj hn hP hu hv
  have he : (table hb (box (extentBox m j)) x).Faithful (hu.family hc).read
      k (p.s j) (Wedge.tolerance k) (p.τ j) :=
    h.light Expense.Position.budget_le (hu.sensed hc hj hn)
  rw [← direct_word hu hb]
  exact Bundle.calibrated (A := A) (S := (box (extentBox m j))) (Q := table hb (box (extentBox m j)) x) (ι := ι)
    (I := fun i => Expense.Report A m j (diameter ρ (u i)) (u i).1)
    (T := fun i => (hu.place i).position.read hc)
    (U := fun i => ↑(outer m j (diameter ρ (u i)) (u i).1))
    (f := fun i => report (Expense.pointKernel A ⟨(u i).1,(hu.place i).position.point⟩)
      (direct lab U s j x (u i)))
    (g := fun i => report
      (Entry.sample K (0,{(v i).1}) (((hu.place i).at_parent (hv i)).actual hc).letter.within)
      (previous lab U s j x (v i)))
    h.late hP h.small he hu.apart (fun i => h.point (hu.place i) (hv i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
