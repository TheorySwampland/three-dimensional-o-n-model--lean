module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Solitary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Ends
import Mathlib.Algebra.BigOperators.Fin

/-! Families of magnetic points, optionally with one chain. Products over
all legs of a family respect its decomposition into two lists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound run)
open Diagram (Chain)

/-- A family with no marks. -/
def Plain (w : Family) : Prop := ∀ i, (w.2 i).marks = 0

/-- A single chain and the data at its first sphere. -/
def OneChain (w : Family) (q : Sphere) (n : ℕ) : Prop :=
  ∃ i, w.2 i = .inr (q.1,q.2,n) ∧ ∀ j, j ≠ i → (w.2 j).marks = 0

/-- The product of a table-valued function over the legs of a family. -/
def allLegs (f : Point 2 × Spacing × Fin 2 → Mobius.Table) (w : Family) : Mobius.Table :=
  ∏ i, if (w.2 i).marks = 0 then f (w.2 i).pin else 1

variable {n : ℕ} {q : Sphere} {v w : Family}

theorem allLegs_draw (w : Family) (f : Point 2 × Spacing × Fin 2 → Mobius.Table) :
    (∏ i, f ((draw (kinds w) w.2).1 i)) = allLegs f w := by
  let s := single (kinds w)
  have hm : Finset.univ.image (pick s) = s := s.image_orderEmbOfFin_univ rfl
  change (∏ i : Fin s.card, f (w.2 (pick s i)).pin) = _
  calc
    _ = ∏ j ∈ s, f (w.2 j).pin := by
      rw [← Finset.prod_image (f := fun j => f (w.2 j).pin) (pick s).injective.injOn,hm]
    _ = _ := Finset.prod_filter _ _

theorem allLegs_join (f : Point 2 × Spacing × Fin 2 → Mobius.Table) (v w : Family) :
    allLegs f (join v w) = allLegs f v * allLegs f w := by
  unfold allLegs join
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem allLegs_ring (f : Point 2 × Spacing × Fin 2 → Mobius.Table) (q : Sphere) (n : ℕ) :
    allLegs f (ring q n) = 1 := by
  cases n with
  | zero => exact Finset.prod_of_isEmpty (ι := Fin 0) _
  | succ n =>
    change (∏ _ : Fin 1, if n + 1 = 0 then f (q.1,q.2,0) else 1) = _
    simp

theorem Plain.join (hv : Plain v) (hw : Plain w) : Plain (Flow.join v w) := by
  intro i
  cases i using Fin.addCases with
  | left i => simp only [Flow.join,Fin.append_left,hv i]
  | right i => simp only [Flow.join,Fin.append_right,hw i]

theorem Plain.ring (q : Sphere) : Plain (Flow.ring q 0) := fun i => Fin.elim0 i

theorem OneChain.ring (q : Sphere) (n : ℕ) : OneChain (Flow.ring q (n+1)) q n :=
  ⟨(0 : Fin 1),rfl,fun j hj => absurd (Subsingleton.elim (α := Fin 1) j 0) hj⟩

theorem OneChain.join_right (hv : OneChain v q n) (hw : Plain w) : OneChain (join v w) q n := by
  obtain ⟨i,hi,h⟩ := hv
  refine ⟨i.castAdd w.1,?_,?_⟩
  · simp only [join,Fin.append_left,hi]
  · intro j hj
    cases j using Fin.addCases with
    | left j =>
      simp only [join,Fin.append_left]
      exact h j fun e => hj (congrArg (Fin.castAdd _) e)
    | right j => simp only [join,Fin.append_right,hw j]

theorem OneChain.join_left (hv : Plain v) (hw : OneChain w q n) : OneChain (join v w) q n := by
  obtain ⟨i,hi,h⟩ := hw
  refine ⟨Fin.natAdd v.1 i,?_,?_⟩
  · simp only [join,Fin.append_right,hi]
  · intro j hj
    cases j using Fin.addCases with
    | left j => simp only [join,Fin.append_left,hv j]
    | right j =>
      simp only [join,Fin.append_right]
      exact h j fun e => hj (congrArg (Fin.natAdd _) e)

theorem OneChain.drawn (h : OneChain w q n) :
    ∃ j : Chain (form (kinds w)), (∀ i, i = j) ∧
      (draw (kinds w) w.2).2 j = q ∧ (form (kinds w)).2.2 j = n := by
  obtain ⟨i,hi,ho⟩ := h
  let s := chained (kinds w)
  have h₁ : i ∈ Set.range (pick s) := by
    rw [pick,Finset.range_orderEmbOfFin]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change (w.2 i).marks ≠ 0
    rw [hi]
    exact Nat.succ_ne_zero _
  obtain ⟨j,hj⟩ := h₁
  refine ⟨j,fun l => (pick s).injective ?_,?_,?_⟩
  · rw [hj]
    exact Classical.byContradiction fun e => pick_chained (kinds w) l (ho _ e)
  · change (w.2 (pick s j)).seat = q
    rw [hj,hi]
    rfl
  · change (w.2 (pick s j)).marks - 1 = n
    rw [hj,hi]
    rfl

variable {A B Δ : ℝ} {κ : Type} [Fintype κ] {K : Kernel 2} {k : Kit κ}

theorem Plain.plot (hw : Plain w) (h : Sound K Δ k A B) (hl : Legal A B w.2) :
    Flow.plot K Δ k B w = Mobius.Table.value K (allLegs (fieldAt Δ) w) := by
  have he : IsEmpty (Chain (form (kinds w))) :=
    ⟨fun i => pick_chained (kinds w) i (hw _)⟩
  rw [Flow.plot,diagram_bare h (valid_draw (P := kinds w) h.one_lt.le h.large h.ratio (fun _ => rfl) hl) he,
    allLegs_draw]

open scoped Classical in
/-- The contribution of the legs inside a given sphere. -/
def innerLeg (Δ : ℝ) (q : Sphere) (p : Point 2 × Spacing × Fin 2) : Mobius.Table :=
  if Enclosed q p then fieldAt Δ p else 1

open scoped Classical in
/-- The contribution of the legs outside a given sphere. -/
def outerLeg (Δ : ℝ) (q : Sphere) (p : Point 2 × Spacing × Fin 2) : Mobius.Table :=
  if Enclosed q p then 1 else fieldAt Δ p

theorem OneChain.plot (hw : OneChain w q n) (h : Sound K Δ k A B) (hl : Legal A B w.2) :
    Flow.plot K Δ k B w = Mobius.Table.value K
      (allLegs (outerLeg Δ q) w * run K Δ k B q.1 q.2.val (n+1) (allLegs (innerLeg Δ q) w)) := by
  obtain ⟨j,hj,hq,hn⟩ := hw.drawn
  rw [Flow.plot,diagram_single h (valid_draw (P := kinds w) h.one_lt.le h.large h.ratio (fun _ => rfl) hl) j hj,hq,hn,
    ← allLegs_draw w (outerLeg Δ q),← allLegs_draw w (innerLeg Δ q)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
