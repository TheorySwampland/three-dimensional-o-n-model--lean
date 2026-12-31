module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Definition
public import ONModel3D.StatisticalMechanics.FiniteDLR

/-! Connectivity of a finite collection of open lattice bonds. Bonds
are stored in the positive coordinate direction, and a path may use
either orientation. An isolated vertex reaches only itself. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag

open Relation
open ExternalField.Decay (target)

variable {U V S : Finset Site} {A B : Finset Bond} {e : Bond} {x y z : Site}

theorem mem_bonds : e ∈ bonds U ↔ e.1 ∈ U ∧ target e ∈ U :=
  ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨mem_incident.mpr (.inl h.1),h⟩⟩

theorem bonds_mono (h : U ⊆ V) : bonds U ⊆ bonds V :=
  fun _ he => mem_bonds.mpr ⟨h (mem_bonds.mp he).1,h (mem_bonds.mp he).2⟩

theorem conn_equivalence (A : Finset Bond) : Equivalence (conn A) :=
  EqvGen.equivalence _

theorem conn_refl (A : Finset Bond) (x : Site) : conn A x x := EqvGen.refl _

theorem conn_symm (h : conn A x y) : conn A y x := EqvGen.symm _ _ h

theorem conn_trans (h : conn A x y) (g : conn A y z) : conn A x z := EqvGen.trans _ _ _ h g

theorem conn_edge (he : e ∈ A) : conn A e.1 (target e) :=
  EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩

theorem conn_mono (hAB : A ⊆ B) (h : conn A x y) : conn B x y :=
  EqvGen.mono (fun _ _ ⟨e,he,hu,hv⟩ => ⟨e,hAB he,hu,hv⟩) x y h

theorem conn_iff (h : conn A x y) {P : Site → Prop}
    (he : ∀ e ∈ A, P e.1 ↔ P (target e)) : P x ↔ P y := by
  induction h with
  | rel _ _ h =>
    obtain ⟨e,he',rfl,rfl⟩ := h
    exact he e he'
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ig => exact ih.trans ig

theorem conn_eq (h : conn A x y) {α : Type*} {f : Site → α}
    (he : ∀ e ∈ A, f e.1 = f (target e)) : f x = f y :=
  (conn_iff h (P := fun u => f x = f u) fun e h' => by rw [he e h']).mp rfl

theorem conn_first (hne : x ≠ y) (h : conn A x y) :
    ∃ e ∈ A, e.1 = x ∨ target e = x := by
  by_contra hn
  have hi : x = x ↔ y = x := by
    apply conn_iff (P := fun u => u = x) h
    exact fun e he => ⟨fun h' => (hn ⟨e,he,.inl h'⟩).elim,
      fun h' => (hn ⟨e,he,.inr h'⟩).elim⟩
  exact hne (hi.mp rfl).symm

theorem hit_of_mem (A : Finset Bond) (hx : x ∈ S) : hit A x S :=
  ⟨x,hx,conn_refl ..⟩

theorem hit_mono (hAB : A ⊆ B) (h : hit A x S) : hit B x S := by
  obtain ⟨y,hy,h⟩ := h
  exact ⟨y,hy,conn_mono hAB h⟩

theorem hit_mono_right (hUV : U ⊆ V) (h : hit A x U) : hit A x V := by
  obtain ⟨y,hy,h⟩ := h
  exact ⟨y,hUV hy,h⟩

theorem hit_of_conn (h : conn A x y) (g : hit A y S) : hit A x S := by
  obtain ⟨z,hz,hz'⟩ := g
  exact ⟨z,hz,conn_trans h hz'⟩

theorem hit_first (hx : x ∉ S) (h : hit A x S) :
    ∃ e ∈ A, (e.1 = x ∧ hit A (target e) S) ∨ (target e = x ∧ hit A e.1 S) := by
  obtain ⟨y,hy,hxy⟩ := h
  obtain ⟨e,he,rfl|rfl⟩ := conn_first (show x ≠ y from fun h => hx (h.symm ▸ hy)) hxy
  · exact ⟨e,he,.inl ⟨rfl,y,hy,conn_trans (conn_symm (conn_edge he)) hxy⟩⟩
  exact ⟨e,he,.inr ⟨rfl,y,hy,conn_trans (conn_edge he) hxy⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag
