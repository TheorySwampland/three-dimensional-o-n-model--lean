module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Domain

/-! Separation is preserved in each copy of the labelled exchange. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label

variable {D : Domain} {X Y P N Q Z V : List Site} {x y b : Site} {f : Site → Site}

theorem Layout.receiver (h : Layout D (x::X) Y P N) (hp : Y.Perm (y::Z)) :
    Layout D X Z (x::P) (y::N) :=
  (h.demote.flip.perm hp).demote.flip

theorem Layout.aux (h : Layout D (x::X) Y P N) (hf : Choice D f)
    (hp : Y.Perm (V++Z)) (hq : Q ⊆ Y.map f) :
    Layout D [x] V Q (f x::Z) := by
  have hx := h.pos.center x List.mem_cons_self
  have hy := h.neg.center
  have hv (v) (a : v ∈ V) := hy v (hp.mem_iff.mpr (List.mem_append_left Z a))
  have hz (z) (a : z ∈ Z) := hy z (hp.mem_iff.mpr (List.mem_append_right V a))
  have nd := List.nodup_cons.mp ((hp.cons x).nodup_iff.mp h.centers)
  have nx := (List.nodup_cons.mp h.centers).1
  have nh := List.nodup_append.mp nd.2
  refine ⟨List.nodup_cons.mpr ⟨fun a => nd.1 (List.mem_append_left Z a),nh.1⟩,
    ⟨?_,?_,?_⟩,⟨hv,?_,?_⟩,?_,?_,?_⟩
  · simpa using hx
  · intro u hu a ha
    obtain rfl := List.mem_singleton.mp hu
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp (hq ha)
    intro he
    have heq := D.unique hx (hy v hv') he (hf v (hy v hv')).1
    exact nx (heq.symm ▸ hv')
  · intro u hu hb
    obtain rfl := List.mem_singleton.mp hu
    rcases List.mem_cons.mp hb with he | he
    · exact (hf _ hx).2 he.symm
    · exact nd.1 (List.mem_append_right V he)
  · intro v h₁ z h₂ he
    rcases List.mem_cons.mp h₂ with rfl | h₂
    · have heq := D.unique hx (hv v h₁) (hf _ hx).1 he
      exact nd.1 (List.mem_append_left _ (heq.symm ▸ h₁))
    · have heq := D.unique (hv v h₁) (hz z h₂) he (D.self z (hz z h₂))
      exact nh.2.2 v h₁ z h₂ heq
  · intro v h₁ h₂
    obtain ⟨y,hm,he⟩ := List.mem_map.mp (hq h₂)
    exact hf.ne (hy _ hm) (hv v h₁) he
  · intro z ht
    obtain ⟨y,hm,rfl⟩ := List.mem_map.mp (hq ht)
    exact hf.site (hy _ hm)
  · intro z ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hf.site hx
    · exact D.contains (hz z ht)
  · intro u h₁ h₂
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp (hq h₁)
    rcases List.mem_cons.mp h₂ with he | he
    · exact nx (hf.inj (hy _ hv') hx he ▸ hv')
    · exact hf.ne (hy _ hv') (hz _ he) rfl

theorem Layout.partner (h : Layout D (x::X) Y P N) (hf : Choice D f) (hb : b ∈ N) :
    Layout D [x] [] (Y.map f) (b::f x::Y) := by
  have hm := h.aux (Q := Y.map f) (V := []) (Z := Y) hf (.refl _) (List.Subset.refl _)
  refine ⟨hm.separate,⟨hm.pos.center,hm.pos.away,?_⟩,⟨by simp,by simp,by simp⟩,
    hm.left,?_,?_⟩
  · intro u hu ht
    obtain rfl := List.mem_singleton.mp hu
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.pos.distinct _ List.mem_cons_self hb
    · exact hm.pos.distinct _ List.mem_cons_self ht
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.right _ hb
    · exact hm.right _ ht
  · intro t ht hu
    rcases List.mem_cons.mp hu with rfl | hu
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
      exact h.neg.away _ hy _ hb (hf _ (h.neg.center _ hy)).1
    · exact hm.apart _ ht hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label
