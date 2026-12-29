module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage
import Mathlib.Tactic.Tauto

/-! Identification of both conditioning records on the original grid.
The exterior omits precisely the two discarded interiors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Plane (Bit block)
open Plane.Bridge (Config)
open Plane.Bridge.Bits (table)

private def Reads {I : Type} (s : Finset Bit) (q : Config → I) : Prop :=
  ∀ x y, q x = q y ↔ ∀ k ∈ s, Plane.word x k = Plane.word y k

private theorem reads_observe (s : Finset Bit) : Reads s (observe s) := by
  intro x y
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h _ i.property⟩

private theorem Reads.pair {I J : Type} {s t : Finset Bit} {q : Config → I} {r : Config → J}
    (hq : Reads s q) (hr : Reads t r) : Reads (s ∪ t) (fun x => (q x,r x)) := by
  intro x y
  rw [Prod.mk.injEq, hq x y, hr x y]
  exact ⟨fun ⟨a,b⟩ i hi => (Finset.mem_union.mp hi).elim (a i) (b i),
    fun h => ⟨fun i hi => h i (Finset.mem_union_left _ hi),
      fun i hi => h i (Finset.mem_union_right _ hi)⟩⟩

private theorem Reads.comap {I : Type} [Fintype I] [m : MeasurableSpace I]
    [MeasurableSingletonClass I] {s : Finset Bit} {q : Config → I}
    (h : Reads s q) (hm : Measurable q) : m.comap q = table s := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨E,hE,rfl⟩
    exact ⟨hm hE,fun x y hxy => by rw [Set.mem_preimage, Set.mem_preimage, (h x y).mpr hxy]⟩
  intro E hE
  refine ⟨q '' E, (Set.toFinite _).measurableSet, Set.ext fun x => ?_⟩
  exact ⟨fun ⟨y,hy,hyx⟩ => (hE.2 y x ((h y x).mp hyx)).mp hy, fun hx => ⟨x,hx,rfl⟩⟩

theorem observe_comap (s : Finset Bit) :
    MeasurableSpace.comap (observe s) inferInstance = table s :=
  (reads_observe s).comap (measurable_observe s)

theorem data_table (s t S T D : Finset Bit) (ν : Measure Config) (f g : Config → ℝ) :
    data (ring (rows s t S T)) (observe (D \ (S ∪ T))) ν f g =
      reading (table ((S \ s) ∪ (T \ t) ∪ (D \ (S ∪ T))))
        (table ((S \ s) ∪ (T \ t))) ν f g := by
  have hr : Reads ((S \ s) ∪ (T \ t)) (ring (rows s t S T)) :=
    (reads_observe _).pair (reads_observe _)
  have hm := measurable_ring (measurable_rows s t S T)
  rw [data, (hr.pair (reads_observe _)).comap (hm.prodMk (measurable_observe _)), hr.comap hm]

variable {A B P Q D : Finset Sweep.Site}

private theorem exterior (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hD : P ∪ Q ⊆ D) :
    P \ A ∪ (Q \ B) ∪ (D \ (P ∪ Q)) = D \ (A ∪ B) := by
  ext i
  have ha' : i ∈ A → i ∈ P := fun hi => ha hi
  have hb' : i ∈ B → i ∈ Q := fun hi => hb hi
  have hd' : i ∈ P → i ∈ Q → False := fun hi hj => Finset.disjoint_left.mp hd hi hj
  have hD' : i ∈ P ∨ i ∈ Q → i ∈ D := fun hi => hD (Finset.mem_union.mpr hi)
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem data_block (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hD : P ∪ Q ⊆ D)
    (m : ℕ) (ν : Measure Config) (f g : Config → ℝ) :
    data (ring (rows (block m A) (block m B) (block m P) (block m Q)))
      (observe (block m D \ (block m P ∪ block m Q))) ν f g =
    reading (table (block m (D \ (A ∪ B))))
      (table (block m ((P \ A) ∪ (Q \ B)))) ν f g := by
  rw [data_table, ← exterior ha hb hd hD]
  simp only [Plane.block_sdiff, Plane.block_union]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
