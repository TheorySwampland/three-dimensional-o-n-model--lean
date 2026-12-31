module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Sequence

/-! A wall retains the whole private sequence on its annulus,
but reads the fine input only on a specified subset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Finset Trace
open Carrier.Balance (extendBy)
open UniqueCFT.Report (Law)
open scoped Classical

variable {F U C : Type} {V D S : Finset Site} {x y z : Trace.Pattern (F × U) V}

def keep (D : Finset Site) (x : Trace.Pattern F V) : Trace.Pattern (Option F) V :=
  fun j => if j.val ∈ D then some (x j) else none

theorem keep_iff {x y : Trace.Pattern F V} :
    keep D x = keep D y ↔ ∀ j : ↥V, j.val ∈ D → x j = y j := by
  constructor
  · intro h j hj
    simpa only [keep,ite_eq_left hj,Option.some.injEq] using congrFun h j
  intro h
  funext j
  by_cases hj : j.val ∈ D
  · rw [keep,keep,ite_eq_left hj,ite_eq_left hj,h j hj]
  simp [keep,hj]

def wall (D S : Finset Site) (x : Trace.Pattern (F × U) V) :=
  (keep D (Prod.snd ∘ x),keep (D ∩ S) (Prod.fst ∘ x))

theorem wall_iff : wall D S x = wall D S y ↔
    ∀ j : ↥V, j.val ∈ D → (x j).2 = (y j).2 ∧ (j.val ∈ S → (x j).1 = (y j).1) := by
  rw [wall,wall,Prod.mk.injEq,keep_iff,keep_iff]
  exact ⟨fun h j hj => ⟨h.1 j hj,fun hs => h.2 j (mem_inter.mpr ⟨hj,hs⟩)⟩,
    fun h => ⟨fun j hj => (h j hj).1,fun j hj =>
      (h j (mem_inter.mp hj).1).2 (mem_inter.mp hj).2⟩⟩

def patch (D : Finset Site) (x z : Trace.Pattern (F × U) V) : Trace.Pattern (F × U) V :=
  fun j => ((z j).1,if j.val ∈ D then (x j).2 else (z j).2)

theorem patch_change {T : Finset Site} (ht : Disjoint T D)
    (hs : ∀ j : ↥V, j.val ∈ D → j.val ∈ S → (x j).1 = (y j).1) :
    Change (wall D S) (keep T) (wall D S x) (wall D S y) (patch D y) (patch D x) := by
  constructor
  · intro z hz
    refine wall_iff.mpr fun j hj => ⟨ite_eq_left hj,fun h => ?_⟩
    exact ((wall_iff.mp hz j hj).2 h).trans (hs j hj h)
  · intro z _
    exact keep_iff.mpr fun j hj => Prod.ext rfl (ite_eq_right (disjoint_left.mp ht hj))
  intro z hz
  funext j
  refine Prod.ext rfl ?_
  by_cases hj : j.val ∈ D
  · exact (ite_eq_left hj).trans (wall_iff.mp hz j hj).1.symm
  exact (ite_eq_right hj).trans (ite_eq_right hj)

variable [Fintype U]

def Private (K : F → Law U) (b : U → C) :=
  ∀ i j u v, b u = b v → (K i).mass u * (K j).mass v = (K i).mass v * (K j).mass u

theorem terminal (K : F → Law U) : Private K id := by
  intro i j u v h
  rw [show u = v from h]

theorem step [Fintype C] (K : F → Law C) (J : C → Law U) :
    Private (extendBy K J) Prod.fst := by
  rintro i j ⟨u,x⟩ ⟨v,y⟩ h
  change u = v at h
  subst v
  change ((K i).mass u * (J u).mass x) * ((K j).mass u * (J u).mass y) =
    ((K i).mass u * (J u).mass y) * ((K j).mass u * (J u).mass x)
  rw [mul_mul_mul_comm,mul_comm ((J u).mass x),← mul_mul_mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
