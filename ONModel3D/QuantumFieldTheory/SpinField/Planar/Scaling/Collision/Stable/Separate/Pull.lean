module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Definition

/-! Positive and negative occurrences of a label can be mapped to
different positions. Optional factors are mapped according to their
own sign. The two insertion inequalities then use different labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Removal (mark_map)

variable {I J : Type} {F : Stable.Data I}

theorem Top.Edge.pullPair (f g : J → I) {a b : J} {p n : List J}
    (h : Top.Edge F (f a) (g b) (p.map f) (n.map g)) :
    Top.Edge (fun p n => F (p.map f) (n.map g)) a b p n := by
  rw [Top.Edge,mark_map] at h
  exact h

namespace Stable

theorem Symmetric.pullPair (h : Symmetric F) (f g : J → I) :
    Symmetric (fun p n => F (p.map f) (n.map g)) where
  perm hp hn := h.perm (hp.map f) (hn.map g)
  neutral p n he := h.neutral _ _ (by simpa only [List.length_map] using he)
  real p n := h.real _ _

theorem gen_pullPair (F : Data I) (f g : J → I) (l : List (Factor J)) (p n : List J) :
    gen (fun u v => F (u.map f) (v.map g)) l p n =
      gen F (l.map fun a => (a.1, a.2.1, if a.2.1 then f a.2.2 else g a.2.2))
        (p.map f) (n.map g) := by
  induction l generalizing p n with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨a,_ | _,i⟩ <;> simp [gen,ih]

theorem HalfPlane.pullPair {W : I → Prop} {V : J → Prop}
    (h : HalfPlane W F) (f g : J → I) (hf : ∀ i, V i → W (f i)) (hg : ∀ i, V i → W (g i)) :
    HalfPlane V (fun p n => F (p.map f) (n.map g)) := by
  have good {p : List J} (hp : Good V p) {u : J → I} (hu : ∀ i, V i → W (u i)) :
      Good W (p.map u) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact hu i (hp i hi)
  intro l p n hl hp hn x hx
  have ha : Allowed W (l.map fun a => (a.1, a.2.1, if a.2.1 then f a.2.2 else g a.2.2)) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hb',hw⟩ := hl b hb
    exact ⟨hb',by dsimp only; split; exact hf _ hw; exact hg _ hw⟩
  simp only [gen_pullPair,List.map_cons]
  exact ⟨(h _ _ _ ha (good hp hf) (good hn hg) (f x) (hf _ hx)).1,
    (h _ _ _ ha (good hp hf) (good hn hg) (g x) (hg _ hx)).2⟩

theorem Result.pullPair (h : Result F) (f g : J → I) :
    Result (fun p n => F (p.map f) (n.map g)) where
  symmetric := h.symmetric.pullPair f g
  halfPlane := h.halfPlane.pullPair f g (fun _ _ => trivial) (fun _ _ => trivial)
  edge a b p n := Top.Edge.pullPair f g (h.edge _ _ _ _)
  nonneg _ _ := h.nonneg _ _
  vacuum := h.vacuum
  remove a p n := by
    have he := h.remove (f a) (p.map f) (n.map g)
    rw [mark_map] at he
    exact he

end Stable
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
