module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Chart.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Exterior

/-! At an interior lattice site, the six distinct chart bonds exhaust the
incident edges of any network with degree at most six. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal)

private def latticeIncident (x : Site) (a : Bool × Fin 3) : LatticeBond :=
  (if a.1 then x else x - Pi.single a.2 1,a.2)

private theorem latticeIncident_injective (x : Site) : Function.Injective (latticeIncident x) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ he
  have hi : i = j := congrArg Prod.snd he
  subst j
  have hx := congrFun (congrArg Prod.fst he) i
  cases s <;> cases t <;> simp [latticeIncident] at hx ⊢; omega

private theorem latticeIncident_ends (x : Site) (a : Bool × Fin 3) :
    (latticeIncident x a).1 = x ∨ target (latticeIncident x a) = x := by
  rcases a with ⟨s,i⟩
  cases s <;> simp [latticeIncident,target]

private theorem latticeIncident_internal {n : ℕ} (hn : 0 < n) {x : Site}
    (hx : x ∈ box (n-1)) (a : Bool × Fin 3) :
    latticeIncident x a ∈ internalBonds (box n) := by
  rcases a with ⟨s,i⟩
  have hx' := Angle.box_le_box (Nat.sub_le n 1) hx
  have hh := Pressure.neighbor hx i
  rw [Nat.sub_add_cancel hn] at hh
  rw [mem_internal]
  cases s
  · exact ⟨hh.2,by simpa [latticeIncident,target] using hx'⟩
  · exact ⟨hx',hh.1⟩

namespace Chart

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Network V E} {n : ℕ} (c : Chart G n)

omit [Fintype V] [DecidableEq E] in
private theorem support_of_incident (hn : 0 < n)
    (hdegree : ∀ v : V, (Finset.univ.filter (fun e => G.start e = v ∨ G.stop e = v)).card ≤ 6)
    (x : ↥(box n)) (hx : x.val ∈ box (n-1)) {e : E}
    (he : G.start e = c.vertex x ∨ G.stop e = c.vertex x) :
    e ∈ c.support := by
  let b (a : Bool × Fin 3) : ↥(internalBonds (box n)) :=
    ⟨latticeIncident x.val a,latticeIncident_internal hn hx a⟩
  let s : (Bool × Fin 3) ↪ E :=
    ⟨fun a => c.edge (b a), fun _ _ h =>
      latticeIncident_injective x.val (congrArg Subtype.val (c.edge.injective h))⟩
  let D := Finset.univ.map s
  let J := Finset.univ.filter (fun e => G.start e = c.vertex x ∨ G.stop e = c.vertex x)
  have hD : D.card = 6 := by simp [D,Fintype.card_prod]
  have hsub : D ⊆ J := by
    intro q hq
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change G.start (c.edge (b a)) = c.vertex x ∨ G.stop (c.edge (b a)) = c.vertex x
    have hh : bondStart (b a) = x ∨ bondStop (b a) = x :=
      (latticeIncident_ends x.val a).imp Subtype.ext Subtype.ext
    have hv := hh.imp (congrArg (fun y => c.vertex y)) (congrArg (fun y => c.vertex y))
    rcases c.ends (b a) with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · rw [hs,ht]
      exact hv
    · rw [hs,ht]
      exact hv.symm
  have hdj : D = J := Finset.eq_of_subset_of_card_le hsub ((hdegree (c.vertex x)).trans_eq hD.symm)
  have hDe : e ∈ D := hdj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hDe
  exact (c.mem_support e).mpr ⟨b a,ha⟩

theorem sealed_of_degree (hn : 0 < n)
    (hdegree : ∀ v : V, (Finset.univ.filter (fun e => G.start e = v ∨ G.stop e = v)).card ≤ 6) :
    c.Sealed Finset.univ := by
  intro e he
  have hs : e ∉ c.support := (Finset.mem_sdiff.mp he).2
  have hout (v : V) (hv : G.start e = v ∨ G.stop e = v) : v ∈ c.outside := by
    unfold outside
    refine Finset.mem_compl.mpr fun h => ?_
    obtain ⟨x,hx,hx'⟩ := Finset.mem_map.mp h
    rw [← hx'] at hv
    exact hs (c.support_of_incident hn hdegree x (Finset.mem_filter.mp hx).2 hv)
  exact ⟨hout _ (.inl rfl),hout _ (.inr rfl)⟩

end Chart

namespace Network

variable {V E : Type} {n : ℕ} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (point : Site → V) (index : LatticeBond → E)
    (hp : Set.InjOn point (box n : Set Site))
    (hj : ∀ b ∈ internalBonds (box n), G.Joins (index b) (point b.1) (point (target b)))

theorem chartOfJoin_sealed (hn : 0 < n)
    (hdegree : ∀ v : V, (Finset.univ.filter (fun e => G.start e = v ∨ G.stop e = v)).card ≤ 6) :
    (G.chartOfJoin point index hp hj).Sealed Finset.univ :=
  (G.chartOfJoin point index hp hj).sealed_of_degree hn hdegree

end Network
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
