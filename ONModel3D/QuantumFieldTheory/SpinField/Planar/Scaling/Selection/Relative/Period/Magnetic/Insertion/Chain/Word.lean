module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Similar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Nodes
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Functional

/-! The ordinary insertion extends linearly to the commutative word algebra, with value zero at coincidences. Only reindexing of plain words is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)

open Letter.Period.Magnetic.Short (locations)
open Letter.Period.Magnetic.Short.Free (pins placed placed_center)
open Recovery.Local.Word (Reorders)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open scoped Classical
variable {J : Type} [CommRing J] [Algebra ℝ J] (I : Family → Point 2 → J)
    (hi : ∀ {v w : Family}, Reorders v w → ∀ y, I v y = I w y)
    (y : Point 2)

def leafOf (O : Family) : Family := ⟨O.1,fun i => .inl (O.2 i).pin⟩

theorem leaf_plain (O : Family) : Plain (leafOf O) := fun _ => rfl

theorem leaf_fixed {O : Family} (h : Plain O) : leafOf O = O := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  change Sum.inl (O.2 i).pin = O.2 i
  have h₁ := h i
  cases he : O.2 i with
  | inl _ => rfl
  | inr _ => rw [he] at h₁; exact (Nat.succ_ne_zero _ h₁).elim

theorem reorders {v w : Family} (h : pins v = pins w) : Reorders (leafOf v) (leafOf w) := by
  obtain ⟨i,v⟩ := v
  obtain ⟨j,w⟩ := w
  have he : i = j := (Short.Free.pins_size ⟨i,v⟩).symm.trans
    ((congrArg Multiset.card h).trans (Short.Free.pins_size ⟨j,w⟩))
  subst j
  obtain ⟨σ,hσ⟩ := Short.Free.order (fun k => (v k).pin) (fun k => (w k).pin) h
  exact ⟨σ,fun k => congrArg Sum.inl (hσ k)⟩

def Apart (y : Point 2) (O : Family) : Prop :=
  Function.Injective (locations O) ∧ ∀ i, locations O i ≠ y

theorem Apart_reorder {v w : Family} (h : Reorders v w) : Apart y v → Apart y w := by
  obtain ⟨σ,hσ⟩ := h
  have hx (i) : locations v i = locations w (σ i) := congrArg Item.center (hσ i)
  rintro ⟨hi,hv⟩
  constructor
  · intro i j he
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [← hx,← hx] at he
    exact congrArg σ (hi he)
  intro i
  obtain ⟨i,rfl⟩ := σ.surjective i
  rw [← hx]
  exact hv _

def filtered (O : Family) : J := if Apart y (leafOf O) then I (leafOf O) y else 0

omit [Algebra ℝ J] in
include hi in
theorem filtered_pin : (filtered I y).FactorsThrough pins := by
  intro v w h
  have hf : Apart y (leafOf v) ↔ Apart y (leafOf w) :=
    ⟨Apart_reorder y (reorders h),Apart_reorder y (reorders h.symm)⟩
  rw [filtered,filtered,hf,hi (reorders h)]

def pulse : Space J →ₗ[J] J := functional (Function.extend pins (filtered I y) 0)

omit [Algebra ℝ J] in
include hi in
theorem pulse_leaf {O : Family} (hw : Plain O) :
    pulse I y (word J O) = if Apart y O then I O y else 0 := by
  rw [pulse,word,functional_finset]
  have ht := (filtered_pin I hi y).extend_apply (0 : Multiset Mark.Leg → J) O
  exact ht.trans (by rw [filtered,leaf_fixed hw])

omit [Algebra ℝ J] in
include hi in
theorem pulse_word {O : Family} (hw : Mark.Interior O) (hy : ∀ i, locations O i ≠ y) :
    pulse I y (word J O) = I O y := by
  rw [pulse_leaf I hi y hw.1,ite_eq_left (show Apart y O from ⟨hw.2,hy⟩)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
