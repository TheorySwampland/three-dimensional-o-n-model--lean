module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Entry
public import UniqueCFT.Entropy.StateSymmetry

/-! Relabeling commutes with restriction of digit patterns. A matrix
entry on any ambient region respects the same permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (Bit data)
open Scaling.Equator.Plane.Bridge (Config Row)

variable {s t u : Finset Bit}

theorem restrict_relabel (e : Equiv.Perm Bit) (h : s ⊆ u) (a : Row u) :
    Wave.restrictBits (Finset.map_subset_map.mpr h) (relabel e u a) =
      relabel e s (Wave.restrictBits h a) := by
  let es := s.equivMap e.toEmbedding
  let eu := u.equivMap e.toEmbedding
  have hmap : s.map e.toEmbedding ⊆ u.map e.toEmbedding := Finset.map_subset_map.mpr h
  funext j
  obtain ⟨i, rfl⟩ := es.surjective j
  change a (eu.symm ⟨(es i).val, hmap (es i).property⟩) =
    a ⟨(es.symm (es i)).val, h (es.symm (es i)).property⟩
  have hi : (⟨(es i).val, hmap (es i).property⟩ : ↥(u.map e.toEmbedding)) =
      eu ⟨i.val, h i.property⟩ := rfl
  rw [hi, eu.symm_apply_apply, es.symm_apply_apply]

def entry (ν : ProbabilityMeasure Config) (hs : s ⊆ u) (ht : t ⊆ u)
    (x y : Row s) (a b : Row u) : ℂ :=
  if Wave.restrictBits hs a = x ∧ Wave.restrictBits hs b = y ∧
      Wave.restrictBits ht a = Wave.restrictBits ht b then
    (localState (data ν) u a b : ℂ)
  else 0

theorem entry_relabel {ν : ProbabilityMeasure Config} (e : Equiv.Perm Bit)
    (he : CylinderInvariant (data ν) e) (hs : s ⊆ u) (ht : t ⊆ u)
    (x y : Row s) (a b : Row u) :
    entry ν (Finset.map_subset_map.mpr hs) (Finset.map_subset_map.mpr ht)
      (relabel e s x) (relabel e s y) (relabel e u a) (relabel e u b) =
      entry ν hs ht x y a b := by
  simp only [entry, restrict_relabel e hs a, restrict_relabel e hs b, restrict_relabel e ht a,
    restrict_relabel e ht b, Equiv.apply_eq_iff_eq, he.localState_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
