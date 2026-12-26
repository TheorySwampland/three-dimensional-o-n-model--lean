module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Stability of the magnetic table at every spacing and under mixed
moment convergence. A weak cluster point in a probe unit inherits
these properties by extracting moments on its witnessing sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical NonGaussian Collision Filter
open Collision.Removal (mark mark_map)

private theorem windows (p : List Label) : Windows (p.map Subtype.val) := by
  intro u hu
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hu
  exact f.property

theorem law_regular {ν : State} {S : LatticeFamily} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (z : UnitFn) (a : Spacing) : RegularLaw (law ν S z a) where
  products := integrable_law ν hS z a
  stable := {
    symmetric := {
      perm := fun hp hn =>
        (moment_perm_left _ (hp.map Subtype.val) _).trans (moment_perm_right _ (hn.map Subtype.val) _)
      neutral := fun p n he => law_moment_unbalanced hν hS z a (windows p) (windows n)
        (by simpa only [List.length_map] using he)
      real := fun p n => law_moment_real hν hS z a (windows p) (windows n) }
    halfPlane := (law_halfPlane hν hS z a).pull Subtype.val (fun f _ => f.property)
    edge := fun x y p n => Top.Edge.pull Subtype.val
      (law_edge hν hS z a x.property y.property (windows p) (windows n))
    nonneg := fun p n => law_moment_nonneg hν hS z a (windows p) (windows n)
    vacuum := by simp [table, moment]
    remove := by
      intro x p n
      have he := law_moment_remove hν hS z a x.property (windows p) (windows n)
      change _ ≤ mark (fun y m => (moment (law ν S z a) [x.val] [y]).re *
        (moment (law ν S z a) (p.map Subtype.val) m).re) (n.map Subtype.val) at he
      rw [mark_map] at he
      exact he }

theorem RegularLaw.of_limit {ι : Type} {L : Filter ι} [L.NeBot] {X : ι → FieldLaw 2}
    {μ : FieldLaw 2} (hx : ∀ i, RegularLaw (X i)) (hl : HasFieldLimit L X μ) :
    RegularLaw μ where
  products := hasProducts_limit hl
  stable := Stable.Result.of_tendsto (L := L) (A := fun i => table (X i))
    (Eventually.of_forall fun i => (hx i).stable)
    (fun p n => tendsto_moment hl (p.map Subtype.val) (n.map Subtype.val))

theorem cluster_regular {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hm : μ ∈ clusterLaws ν S p) : RegularLaw μ := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨a,ha,hl⟩ := hm
  obtain ⟨k,ρ,hk,ht,_⟩ := probe_extract hν hS hp ha
  have he : ρ = μ := tendsto_nhds_unique ht.1 (hl.comp hk.tendsto_atTop)
  rw [← he]
  exact RegularLaw.of_limit (fun j => law_regular hν hS (probeUnit ν S p) (a (k j))) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
