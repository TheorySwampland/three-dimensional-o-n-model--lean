module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Exchange

/-! The ordinary labels in the one-far-end exchange of
embedding/association/residence-power.md carry individual weights.
At a double center only ordinary labels of the opposite sign can
occupy an auxiliary site. Repeated labels of that sign are allowed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label

structure Domain where
  centers : Set Site
  sites : Set Site
  zone : Site → Site → Prop
  self : ∀ x ∈ centers, zone x x
  included : ∀ {x y}, x ∈ centers → zone x y → y ∈ sites
  unique : ∀ {x y z}, x ∈ centers → y ∈ centers → zone x z → zone y z → x = y

variable {D : Domain} {X Y P N Q Z : List Site} {x y b : Site} {f : Site → Site}

def Choice (D : Domain) (f : Site → Site) : Prop :=
  ∀ x ∈ D.centers, D.zone x (f x) ∧ f x ≠ x

structure Side (D : Domain) (X P N : List Site) : Prop where
  center : ∀ x ∈ X, x ∈ D.centers
  away : ∀ x ∈ X, ∀ z ∈ P, ¬ D.zone x z
  distinct : ∀ x ∈ X, x ∉ N

structure Layout (D : Domain) (X Y P N : List Site) : Prop where
  separate : (X ++ Y).Nodup
  pos : Side D X P N
  neg : Side D Y N P
  left : ∀ z ∈ P, z ∈ D.sites
  right : ∀ z ∈ N, z ∈ D.sites
  apart : ∀ z ∈ P, z ∉ N

theorem Domain.contains (hx : x ∈ D.centers) : x ∈ D.sites :=
  D.included hx (D.self _ hx)

theorem Choice.site (h : Choice D f) (hx : x ∈ D.centers) : f x ∈ D.sites :=
  D.included hx (h _ hx).1

theorem Choice.ne (h : Choice D f) (hx : x ∈ D.centers) (hy : y ∈ D.centers) : f x ≠ y := by
  intro he
  have hz := (h _ hx).1
  rw [he] at hz
  exact (h _ hx).2 (he.trans (D.unique hx hy hz (D.self _ hy)).symm)

theorem Choice.inj (h : Choice D f) (hx : x ∈ D.centers) (hy : y ∈ D.centers)
    (he : f x = f y) : x = y :=
  D.unique hx hy (h _ hx).1 (he.symm ▸ (h _ hy).1)

theorem Layout.flip (h : Layout D X Y P N) : Layout D Y X N P :=
  ⟨List.perm_append_comm.nodup_iff.mp h.separate,h.neg,h.pos,h.right,h.left,
    fun _ hn hp => h.apart _ hp hn⟩

theorem Layout.centers (h : Layout D (x::X) Y P N) : (x::Y).Nodup := by
  obtain ⟨hn,hs⟩ := List.nodup_cons.mp h.separate
  exact List.nodup_cons.mpr ⟨fun hy => hn (List.mem_append_right _ hy),
    (List.nodup_append.mp hs).2.1⟩

theorem Layout.in_set (h : Layout D (x::X) Y P N) : ∀ z ∈ x::Y, z ∈ D.centers := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact h.pos.center _ List.mem_cons_self
  · exact h.neg.center _ hz

theorem Layout.demote (h : Layout D (x::X) Y P N) :
    Layout D X Y (x::P) N := by
  have hh := List.nodup_cons.mp h.separate
  have hx := h.pos.center x List.mem_cons_self
  refine ⟨hh.2,⟨fun _ hz => h.pos.center _ (List.mem_cons_of_mem _ hz),?_,?_⟩,
    ⟨h.neg.center,h.neg.away,?_⟩,?_,h.right,?_⟩
  · intro z hz t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · intro he
      have heq := D.unique hx (h.pos.center _ (List.mem_cons_of_mem _ hz)) (D.self _ hx) he
      exact hh.1 (List.mem_append_left _ (heq.symm ▸ hz))
    · exact h.pos.away _ (List.mem_cons_of_mem _ hz) _ ht
  · exact fun z hz ht => h.pos.distinct _ (List.mem_cons_of_mem _ hz) ht
  · intro z hz ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hh.1 (List.mem_append_right _ hz)
    · exact h.neg.distinct _ hz ht
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact D.contains hx
    · exact h.left _ hz
  · intro z hz ht
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.pos.distinct _ List.mem_cons_self ht
    · exact h.apart _ hz ht

theorem Layout.perm (h : Layout D X Y P N) (hp : X.Perm Z) : Layout D Z Y P N :=
  ⟨(hp.append_right Y).nodup_iff.mp h.separate,
    ⟨fun _ hz => h.pos.center _ (hp.mem_iff.mpr hz),
      fun _ hz => h.pos.away _ (hp.mem_iff.mpr hz),
      fun _ hz => h.pos.distinct _ (hp.mem_iff.mpr hz)⟩,
    h.neg,h.left,h.right,h.apart⟩

theorem Layout.remove (h : Layout D X Y P N) (hp : N.Perm (b::Q)) :
    Layout D X Y P Q := by
  have hq (z) (hz : z ∈ Q) : z ∈ N := hp.mem_iff.mpr (List.mem_cons_of_mem _ hz)
  exact ⟨h.separate,⟨h.pos.center,h.pos.away,fun z hz ht => h.pos.distinct z hz (hq _ ht)⟩,
    ⟨h.neg.center,fun z hz t ht => h.neg.away _ hz _ (hq t ht),h.neg.distinct⟩,
    h.left,fun z hz => h.right _ (hq z hz),fun z hz ht => h.apart _ hz (hq z ht)⟩

theorem Layout.receive (h : Layout D X Y P N) (hf : Choice D f) (hy : y ∈ Y) :
    Layout D X Y (f y::P) N := by
  have ht := h.neg.center _ hy
  refine ⟨h.separate,⟨h.pos.center,?_,h.pos.distinct⟩,⟨h.neg.center,h.neg.away,?_⟩,
    ?_,h.right,?_⟩
  · intro x hx z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · intro he
      have heq := D.unique (h.pos.center _ hx) ht he (hf _ ht).1
      exact (List.nodup_append.mp h.separate).2.2 x hx y hy heq
    · exact h.pos.away _ hx _ hz
  · intro z hz ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hf.ne ht (h.neg.center _ hz) rfl
    · exact h.neg.distinct _ hz ha
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hf.site ht
    · exact h.left _ hz
  · intro z hz hn
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.neg.away y hy _ hn (hf _ ht).1
    · exact h.apart _ hz hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label
