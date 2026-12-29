module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Definition

/-! Every interior vertex in an unfolded lattice retains both incident
edges along each axis, independent of the local orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open StatisticalMechanics PhaseDiagram

open XY.Current (internalBonds mem_internal)
open PhaseDiagram.Pressure (box_succ)

namespace Unfolding

variable {V : Type} {d : Fin 3 → V → V} {n : ℕ} (u : Unfolding d n)

def chart : Chart (axis d) n where
  vertex := ⟨fun x => u.point x.val,fun a b h => Subtype.ext (u.inj a.property b.property h)⟩
  edge := ⟨fun e => u.index e.val,fun a b h => Subtype.ext (u.index_inj a.property b.property h)⟩
  ends b := by
    rcases b with ⟨⟨x,j⟩,he⟩
    obtain ⟨hx,hy⟩ := mem_internal.mp he
    have hs := u.step x j hx hy
    change ((u.point (u.base (x,j)) = u.point x ∧
      d j (u.point (u.base (x,j))) = u.point (x + Pi.single j 1)) ∨
      (u.point (u.base (x,j)) = u.point (x + Pi.single j 1) ∧
      d j (u.point (u.base (x,j))) = u.point x))
    by_cases h : u.reverse x j = true
    · exact Or.inr ⟨by simp [base,target,h],by simpa [base,target,h] using hs⟩
    exact Or.inl ⟨by simp [base,h],by simpa [base,h] using hs⟩

theorem index_mem {e : LatticeBond} (he : e ∈ internalBonds (box n)) :
    u.index e ∈ u.chart.support :=
  (Chart.mem_support ..).mpr ⟨⟨e,he⟩,rfl⟩

theorem incident (hn : 0 < n) {x : Site} (hx : x ∈ box (n-1)) (j : Fin 3) :
    (u.point x,j) ∈ u.chart.support ∧ ∃ y, (y,j) ∈ u.chart.support ∧ d j y = u.point x := by
  have hx' := box_succ _ hx
  obtain ⟨hy,hz⟩ := neighbor hx j
  rw [Nat.sub_add_cancel hn] at hx' hy hz
  let z := x - Pi.single j 1
  have he : z + Pi.single j 1 = x := sub_add_cancel _ _
  have hzx : z + Pi.single j 1 ∈ box n := by rwa [he]
  have h₁ := u.index_mem (e := (x,j)) (mem_internal.mpr ⟨hx',hy⟩)
  have h₂ := u.index_mem (e := (z,j)) (mem_internal.mpr ⟨hz,hzx⟩)
  have hr : u.reverse z j = u.reverse x j := (u.orient z j hz hzx).trans (by rw [he])
  by_cases h : u.reverse x j = true
  · refine ⟨?_,u.point (x + Pi.single j 1),?_,?_⟩
    · simpa [index,base,target,hr,h,he] using h₂
    · simpa [index,base,target,h] using h₁
    simpa [h] using u.step x j hx' hy
  refine ⟨?_,u.point z,?_,?_⟩
  · simpa only [index,base,ite_eq_right h] using h₁
  · simpa only [index,base,hr,ite_eq_right h] using h₂
  simpa only [hr,ite_eq_right h,he] using u.step z j hz hzx

variable [Fintype V] [DecidableEq V]

theorem sealed (hn : 0 < n) (hd : ∀ j, Function.Injective (d j))
    (A : Finset (V × Fin 3)) : u.chart.Sealed A := by
  rintro ⟨v,j⟩ he
  have h0 := (Finset.mem_sdiff.mp he).2
  constructor
  · refine Finset.mem_compl.mpr ?_
    intro h
    obtain ⟨x,hx,heq⟩ := Finset.mem_map.mp h
    have h₁ := (u.incident hn (Finset.mem_filter.mp hx).2 j).1
    change u.point x.val = v at heq
    exact h0 (heq ▸ h₁)
  refine Finset.mem_compl.mpr ?_
  intro h
  obtain ⟨x,hx,heq⟩ := Finset.mem_map.mp h
  change u.point x.val = d j v at heq
  obtain ⟨y,hy,he'⟩ := (u.incident hn (Finset.mem_filter.mp hx).2 j).2
  exact h0 ((hd j (he'.trans heq)) ▸ hy)

end Unfolding

namespace Chart

variable {V E V' E' : Type} [DecidableEq E] [DecidableEq E']
    {G : Network V E} {G' : Network V' E'} {n : ℕ} (c : Chart G n) (d : Chart G' n)

theorem match_retained {A : Finset E} {A' : Finset E'}
    (h : ∀ b, c.edge b ∈ A ↔ d.edge b ∈ A') : c.retained A = d.retained A' := by
  unfold retained
  exact congrArg (fun s => Finset.map (XY.Current.internalEmbedding (box n)) s)
    (Finset.filter_congr fun b _ => h b)

theorem lift_retained {F : Finset E}
    (h : ∀ e ∈ F, ∃ b, c.edge b = e) : c.liftBonds (c.retained F) = F := by
  ext e
  constructor
  · intro he
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp he
    exact (c.mem_retained F b).mp ((c.mem_liftBonds _ b).mp he)
  intro he
  obtain ⟨b,rfl⟩ := h e he
  exact (c.mem_liftBonds _ b).mpr ((c.mem_retained F b).mpr he)

theorem retained_near {F : Finset E} {r : ℕ}
    (h : ∀ e ∈ F, ∃ b, c.edge b = e ∧ b.val ∈ internalBonds (box r)) :
    c.retained F ⊆ internalBonds (box r) := by
  intro b hb
  let i := (⟨b,c.retained_subset F hb⟩ : ↥(internalBonds (box n)))
  obtain ⟨j,hj,hb'⟩ := h _ ((c.mem_retained F i).mp hb)
  rw [c.edge.injective hj] at hb'
  exact hb'

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
