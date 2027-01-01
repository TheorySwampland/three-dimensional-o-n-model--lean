module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty
import Mathlib.Tactic.Linarith

/-! Replacing all the satellite inputs uses only the single-slot equality at the same enlargement depth. The central graph jet is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

open Full (Chart)
open Initial.Place (Invariant)
open Initial.Window (shrink)
open Placement (empty)
open Power (shift)

variable {γ : ℝ} (r : Room F q η γ) {P : Probes n F q} {R : Family → Jet ℂ n}
    (g : Chart η P R) (hr : Initial.Place.Invariant F R) (h : Plan F q x j l)
    (m : ℕ) (v : Values n (Mass F q)) {U W : Fin k → Values n (Mass F q)}
    (hw : ∀ i O, Book.Remote F O →
      pair (P O) (fun a => shrink r m (U i a)) = pair (P O) (W i))

def selected (D : Finset (Fin k)) (U W : Fin k → Values n (Mass F q)) (i : Fin k) :=
  if i ∈ D then U i else W i

include g hr hw in
theorem reinsert_at (D : Finset (Fin k)) :
    pair (P empty) (multiply n ((h.layout m D).product η r.fit.one r.upper)
      (Fin.cons v (selected D U W))) =
    pair (P empty) (multiply n ((h.layout m ∅).product η r.fit.one r.upper)
      (Fin.cons v W)) := by
  induction D using Finset.induction_on with
  | empty => rw [show selected ∅ U W = W from funext fun i => ite_eq_right (notMem_empty i)]
  | @insert i D hi ih =>
    refine Eq.trans ?_ ih
    rw [← sub_eq_zero,← pair_sub]
    refine mem_kernel.mp ((h.aligned m D i hi).insert r g g hr (h.wide m D i) ?_ ?_) _
      (Full.exterior_empty F q)
    · intro t ht
      cases t using Fin.cases with
      | zero => rfl
      | succ t =>
        have he : t ≠ i := fun he => ht (congrArg Fin.succ he)
        simp only [Fin.cons_succ,selected,mem_insert,he,false_or]
    intro O hO
    simp only [Fin.cons_succ,selected,mem_insert_self,ite_true,ite_eq_right hi]
    exact hw i O hO

theorem wide_layout :
    h.layout m ∅ = h.layout 0 ∅ := by
  have he : Plan.lengths F j l m (∅ : Finset (Fin k)) = Plan.lengths F j l 0 ∅ := by
    simp only [Plan.lengths,Plan.depth,notMem_empty,ite_false]
  unfold Plan.layout
  congr

include g hr hw in
theorem reinsert (a : Jet ℂ n) :
    a^k * pair (P empty) (multiply n ((h.layout m univ).product η r.fit.one r.upper)
      (Fin.cons v U)) =
    pair (P empty) (multiply n ((h.layout 0 ∅).product η r.fit.one r.upper)
      (Fin.cons v (fun i => shift a (W i)))) := by
  have he := reinsert_at r g hr h m v hw univ
  rw [show selected univ U W = U from funext fun i => ite_eq_left (mem_univ i),wide_layout h m] at he
  rw [tail_shift,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
