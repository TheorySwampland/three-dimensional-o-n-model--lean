module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Distance

/-! Separation conditions on fixed labels. A double center may become
an ordinary endpoint. A window can move between copies without any
new distance condition on its random location. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

variable {r s : ℕ} {D X Y Z : List Site} {P N Q : List Slot} {x y : Site} {b : Slot}

structure Layout (r : ℕ) (D : List Site) (P N : List Slot) : Prop where
  spread : D.Pairwise (Far r)
  pos : ∀ x ∈ D, ∀ a ∈ P, Apart r (.fixed x) a
  neg : ∀ x ∈ D, ∀ b ∈ N, Apart r (.fixed x) b
  ordinary : Ordinary r P N

theorem Apart.mono {a b : Slot} (h : Apart r a b) (hs : s ≤ r) : Apart s a b := by
  cases a <;> cases b
  · exact (Nat.cast_le.mpr hs).trans h
  all_goals trivial

theorem Ordinary.mono (h : Ordinary r P N) (hs : s ≤ r) : Ordinary s P N :=
  fun a ha b hb => (h a ha b hb).mono hs

theorem Layout.flip (h : Layout r D P N) : Layout r D N P :=
  ⟨h.spread,h.neg,h.pos,h.ordinary.symm⟩

theorem Layout.perm (h : Layout r D P N) (hp : D.Perm X) : Layout r X P N :=
  ⟨hp.pairwise h.spread Far.symm, fun a ha => h.pos a (hp.mem_iff.mpr ha),
    fun b hb => h.neg b (hp.mem_iff.mpr hb), h.ordinary⟩

theorem Layout.demote (h : Layout r (x::D) P N) : Layout r D (.fixed x::P) N where
  spread := (List.pairwise_cons.mp h.spread).2
  pos y hy a ha := by
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ((List.pairwise_cons.mp h.spread).1 _ hy).symm
    · exact h.pos y (List.mem_cons_of_mem _ hy) a ha
  neg y hy := h.neg y (List.mem_cons_of_mem _ hy)
  ordinary a ha b hb := by
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.neg x List.mem_cons_self b hb
    · exact h.ordinary a ha b hb

theorem Layout.remove (h : Layout r D P N) (hp : N.Perm (b::Q)) : Layout r D P Q :=
  ⟨h.spread,h.pos,fun x hx a ha =>
    h.neg x hx a (hp.mem_iff.mpr (List.mem_cons_of_mem _ ha)),
    fun a ha c hc => h.ordinary a ha c (hp.mem_iff.mpr (List.mem_cons_of_mem _ hc))⟩

theorem Layout.sampled (h : Layout r D P N) (x : Site) : Layout r D (.window x::P) N where
  spread := h.spread
  pos y hy a ha := by
    rcases List.mem_cons.mp ha with rfl|ha
    · trivial
    · exact h.pos y hy a ha
  neg := h.neg
  ordinary a ha b hb := by
    rcases List.mem_cons.mp ha with rfl|ha
    · trivial
    · exact h.ordinary a ha b hb

theorem Layout.centers (h : Layout r ((x::X)++Y) P N) : (x::Y).Pairwise (Far r) := by
  have ht := List.pairwise_cons.mp h.spread
  exact List.pairwise_cons.mpr ⟨fun a ha => ht.1 a (List.mem_append_right _ ha),
    (List.pairwise_append.mp ht.2).2.1⟩

theorem Layout.receiver (h : Layout r ((x::X)++Y) P N) (hp : Y.Perm (y::Z)) :
    Layout r (X++Z) (.fixed x::P) (.fixed y::N) := by
  have hh : Layout r (X++Y) (.fixed x::P) N := h.demote
  exact (hh.flip.perm ((hp.append_left X).trans List.perm_middle)).demote.flip

theorem Layout.received (h : Layout r ((x::X)++Y) P N)
    (hp : (Y.map Slot.window).Perm (b::Q)) :
    Layout r (X++Y) (b::.fixed x::P) N := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr List.mem_cons_self)
  exact h.demote.sampled z

def Sampled (P : List Slot) : Prop := ∀ a ∈ P, ∃ x, a = Slot.window x

theorem all_sampled (Y : List Site) : Sampled (Y.map Slot.window) := by
  intro a ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨x,rfl⟩

theorem sampled_tail (hp : (Y.map Slot.window).Perm (b::Q)) : Sampled Q :=
  fun a ha => all_sampled Y a (hp.mem_iff.mpr (List.mem_cons_of_mem _ ha))

theorem sampled_layout (x : Site) (h : (D++Y).Pairwise (Far r)) (hp : Sampled P) :
    Layout r D P (.window x::Y.map Slot.fixed) where
  spread := (List.pairwise_append.mp h).1
  pos z _ a ha := by obtain ⟨u,rfl⟩ := hp a ha; trivial
  neg z hz b hb := by
    rcases List.mem_cons.mp hb with rfl|hb
    · trivial
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
      exact (List.pairwise_append.mp h).2.2 z hz u hu
  ordinary a ha b _ := by obtain ⟨u,rfl⟩ := hp a ha; trivial

theorem Layout.fresh (h : Layout r ((x::X)++Y) P N) (hp : N.Perm (b::Q)) :
    Layout r [x] (Y.map Slot.window) (b::.window x::Y.map Slot.fixed) := by
  have ht := sampled_layout (D := [x]) (Y := Y) x h.centers (all_sampled Y)
  refine ⟨ht.spread,ht.pos,?_,?_⟩
  · intro z hz a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · obtain rfl := List.mem_singleton.mp hz
      exact h.neg _ List.mem_cons_self _ (hp.mem_iff.mpr List.mem_cons_self)
    · exact ht.neg z hz a ha
  · intro a ha c _
    obtain ⟨u,rfl⟩ := all_sampled Y a ha
    trivial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
