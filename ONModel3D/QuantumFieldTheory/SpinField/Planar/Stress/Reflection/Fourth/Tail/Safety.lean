module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Support

/-! # No undecided open edge joins a free site to the observed exterior -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

open WallGate WallGate.Angle
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal)

namespace Stage

variable {A Ω U D : Finset Site} {m : Stage} {ω τ : BondState A}
    {H : Finset (BondState A)}

theorem Good.link_of_true (g : m.Good A Ω) {d : Table Ω}
    (e : ↥(internalBonds Ω)) (he : d e = true)
    (hx : e.val.1 ∈ m.V) (hy : target e.val ∈ m.V) :
    m.link (restrictTable g.inc d) e.val.1 (target e.val) := by
  let i : ↥(internalBonds A) := ⟨e.val, mem_internal.mpr ⟨g.sub hx, g.sub hy⟩⟩
  refine Relation.EqvGen.rel _ _ ⟨i, (Band.record_true _).mpr ⟨g.keep _ hx _ hy, ?_⟩, rfl, rfl⟩
  exact he

theorem Good.sealed (g : m.Good A Ω) (v : m.Valid U H) (D : Finset Site)
    (d : Table Ω) (hd : restrictTable g.inc d ∈ H) :
    FK.Sealed (start Ω) (stop Ω) (FK.outer (inside U) (fun _ => betaChi))
      (middle Ω U D m.F) d := by
  intro e he hde
  have hn : ¬ inside U e := fun h => he (ite_eq_left h)
  have hdist : dist e.val.1 (target e.val) ≤ 1 := by
    rw [target, dist_comm, dist_eq_norm, add_comm e.val.1, add_sub_cancel_right, Pi.norm_single]
    simp
  have he' := mem_internal.mp e.property
  have hcl := v.sealed _ hd
  constructor
  · intro hx
    obtain ⟨hu, _, hf⟩ := mem_middle.mp hx
    have hy := g.stay _ (v.subset hu) hf _ he'.2 hdist
    exact hn ⟨hu, hcl _ hu _ (g.link_of_true e hde (v.subset hu) hy)⟩
  · intro hy
    obtain ⟨hu, _, hf⟩ := mem_middle.mp hy
    have hx := g.stay _ (v.subset hu) hf _ he'.1 ((dist_comm _ _).trans_le hdist)
    exact hn ⟨hcl _ hu _ (Band.symm (g.link_of_true e hde hx (v.subset hu))), hu⟩

open Uncolored.Tail (signPut)

theorem Good.blocked (g : m.Good A Ω) (v : m.Valid U H)
    (hs : Disjoint D m.F) (b d : Table Ω) (hd : restrictTable g.inc d ∈ H)
    (hh : m.hit U D (restrictTable g.inc (FK.splice (inside U) b d))) :
    FK.blocked (start Ω) (stop Ω) (middle Ω U D m.F) (region Ω (U ∩ m.F)) b := by
  rintro ⟨c, hc⟩
  let r := restrictTable g.inc (FK.splice (inside U) b d)
  have hcl : m.closed U r := v.sealed _ ((v.restrict g.inc b d).mpr hd)
  obtain ⟨x, hxu, hxd, y, hyf, hxy⟩ := hit_iff.mp hh
  have hyu := hcl _ hxu _ hxy
  have hx := g.inc (g.sub (v.subset hxu))
  have hy := g.inc (g.sub (v.subset hyu))
  let o : ↥Ω := ⟨x, hx⟩
  let f := signPut (middle Ω U D m.F) (fun w => decide (w ∈ region Ω (U ∩ m.F))) c
  let P (z : Site) : Prop := z ∈ U ∧ f (index o z) = false
  have edge (e : ↥(internalBonds A)) (he : Band.record m.s m.L r m.i e = true) :
      P e.val.1 ↔ P (target e.val) := by
    have hl : m.link r e.val.1 (target e.val) := Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
    have hu : e.val.1 ∈ U ↔ target e.val ∈ U :=
      ⟨fun a => hcl _ a _ hl, fun a => hcl _ a _ (Band.symm hl)⟩
    by_cases hm : e.val.1 ∈ U
    · have hi : inside U (includeBond g.inc e) := ⟨hm, hu.mp hm⟩
      have hb := ((Band.record_true _).mp he).2
      change FK.splice (inside U) b d (includeBond g.inc e) = true at hb
      rw [FK.splice, ite_eq_left hi] at hb
      have eq : f (index o e.val.1) = f (index o (target e.val)) := by
        have hm' := mem_internal.mp e.property
        rw [index, index, dite_eq_left (g.inc hm'.1), dite_eq_left (g.inc hm'.2)]
        exact hc _ hb
      exact and_congr hu (by rw [eq])
    · simp [P, hm, mt hu.mpr hm]
  have h0 : P x := by
    have hxf := Finset.disjoint_left.mp hs hxd
    simp [P, hxu, f, signPut, index, hx, mem_middle, hxd, hxf]
  have h1 := ((Band.preserve edge hxy).mp h0).2
  simp [f, signPut, index, hy, mem_middle, hyu, hyf] at h1

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
