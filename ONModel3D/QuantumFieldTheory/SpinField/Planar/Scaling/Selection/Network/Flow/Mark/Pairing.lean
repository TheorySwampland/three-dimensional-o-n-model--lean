module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Template

/-! A pairing at each individual local family extends by linearity to every finite combination of atoms. Previously inserted marks are part of the input state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Slot
open scoped Classical

variable {κ ι J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {x : (ι → ℝ) → Table.Map F.Tone}

variable {R : Family → J} {O : Family} {V : Space J →ₗ[J] J} {b : Chain κ J (Space J)}
    {U : Local F u → Space J}

/-- The ordinary diagram and every positive marked chain between
the outer observation and a local insertion. -/
def Pairing (b : Chain κ J (Space J)) (R : Family → J) (U : Local F u → Space J)
    (O : Family) (V : Space J →ₗ[J] J) : Prop :=
  ∀ w : Local F u, ∀ n : ℕ, R (join O (enter F n w.val)) = V (b.level n (U w))

theorem Pairing.finite (g : Pairing b R U O V) (a : Atom ι F u) (t : Trace ι J) (n : ℕ) :
    a.result t R O n = V (b.level n (a.openState t U)) := by
  rw [Atom.openState,map_sum,map_sum,Atom.result]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g,map_smul,map_smul,smul_eq_mul]

theorem open_template (p : Placement F u) (t : Trace ι J)
    (he : ∀ j, U ⟨F.lowWord j,p.localWord j⟩ = word J (F.lowWord j)) (i : κ) :
    (Atom.template ι p i).openState t U = column F J i := by
  simp only [Atom.openState,Atom.template,he,t.fixed,column]
  rfl

variable (L : Space J →ₗ[J] J) (p : Placement F u)

/-- All the individual identities needed to test an exterior.
Only the last one depends on the chosen observation. -/
structure Linked (b : Chain κ J (Space J)) (R : Family → J) (U : Local F u → Space J)
    (O : Family) (V : Space J →ₗ[J] J) : Prop where
  bridge : Bridge F L b R
  low : ∀ j, U ⟨F.lowWord j,p.localWord j⟩ = word J (F.lowWord j)
  high : ∀ j, Pairing b R U (F.topWord j Frame.unit.2) (view L (F.topWord j Frame.unit.2))
  observation : Pairing b R U O V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
