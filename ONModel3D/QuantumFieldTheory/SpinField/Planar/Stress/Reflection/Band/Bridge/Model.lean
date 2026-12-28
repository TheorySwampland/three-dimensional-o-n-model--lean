module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Owner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Legal

/-! The sign network obtained by contracting the recorded components and retaining the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

variable {r : Region}

/-- Vertices of the contracted graph are labelled by representatives. -/
def node (ρ : BondState (A r)) (i : Fin 2) (x : ↥(A r)) : Node (A r) :=
  (i, owner ρ i x)

def project (x : Node (A r)) : Node (D r) := (x.1, includeSite x.2)

def inner (ρ : BondState (A r)) : Network (Node (A r)) (Bond (A r)) where
  left e := node ρ e.1 (Angle.start (A r) e.2)
  right e := node ρ e.1 (Angle.stop (A r) e.2)

def coeff (u : Pattern 2 (D r)) (i : Fin 2) (x : ↥(A r)) : ℝ :=
  if x.val ∈ S r ∪ T r then |(u (includeSite x)).val i| else 1

theorem coeff_bound (u : Pattern 2 (D r)) (i : Fin 2) (x : ↥(A r)) :
    coeff u i x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold coeff
  split
  · simpa [angle] using angle_mem ∅ ∅ u (i, includeSite x)
  · exact ⟨zero_le_one, le_rfl⟩

def model (ρ : BondState (A r)) (u : Pattern 2 (D r)) : Model (A r) (S r) (T r) where
  owner := owner ρ
  left _ _ := owner_first
  right _ _ := owner_last
  inside _ _ := owner_middle
  coeff := coeff u
  bound := coeff_bound u
  unit _ _ h := ite_eq_right h

theorem graph_model (ρ : BondState (A r)) (u : Pattern 2 (D r)) :
    graph (model ρ u) = inner ρ := rfl

abbrev recState (τ : BondState (D r)) := record r.s r.L (restrict τ)

variable (τ : BondState (D r)) (b : Bond (A r) → Bool)

theorem rec_combine : recState (combine τ b) = recState τ := by
  unfold recState
  rw [← restrict_saved, saved_combine, restrict_saved]

theorem combine_edge (e : Bond (A r)) (he : ¬retain r.s r.L e.2.val.1 (target e.2.val)) :
    flat (combine τ b) (includeEdge e) = b e := by
  simp [flat, combine, includeEdge, e.2.property, he]

theorem combine_on_seen (e : Bond (D r)) (he : seen r e.2.val.1 (target e.2.val)) :
    flat (combine τ b) e = flat τ e := by
  have h := congrFun (congrFun (saved_combine τ b) e.1) e.2
  simpa [saved, flat, he] using h

theorem edge_open {e : Bond (A r)} (hb : Central b) (he : b e = true) :
    flat (combine τ b) (includeEdge e) = true := by
  rw [combine_edge τ b e (fun h => Bool.false_ne_true ((hb e h).symm.trans he))]
  exact he

theorem saved_open {e : Bond (D r)} (he : flat (saved τ) e = true) :
    flat (combine τ b) e = true := by
  have h := congrFun (congrFun (saved_combine τ b) e.1) e.2
  rw [← show flat (saved (combine τ b)) e = flat (saved τ) e from h] at he
  by_cases h' : seen r e.2.val.1 (target e.2.val) <;> simp [saved, flat, h'] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
