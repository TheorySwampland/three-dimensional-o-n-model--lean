module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Code

/-! At a fixed code, either half determines all fine positions. The two halves recover the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box

open Finset

variable {f n : ℕ} {D : Finset (Tag f n)}

variable {B g W R k K : ℕ} {ε b : ℝ} {A : Layout B f} {r : Fin n → Fin B}
  {z : Tag f n → Mark}

variable {u : Tag f n → Mark} {Z : Finset (Tag f n → Mark)}

theorem reflect_inj {p : ℤ} {x y : Site} (h : reflect p x = reflect p y) : x = y :=
  (reflect_twice p x).symm.trans ((congrArg (reflect p) h).trans (reflect_twice p y))

private theorem fine_eq {p : ℤ} {z' : Tag f n → Mark} {e : Fin f} {s : Bool}
    (w : Fin n → ℕ) (hu : code p W D z = u) (hv : code p W D z' = u) (he : .inl e ∈ D)
    (hs : place p w z (.inl e,s) = place p w z' (.inl e,s)) (t : Bool) :
    place p w z (.inl e,t) = place p w z' (.inl e,t) := by
  have ho := same_offset hu hv he
  cases s
  · have hh := reflect_inj (x := (z (.inl e)).2.1) (y := (z' (.inl e)).2.1) (p := p) hs
    rw [hh] at ho
    have hx := sub_right_injective ho
    cases t <;> simp [place, hh, hx]
  · have hx : (z (.inl e)).1 = (z' (.inl e)).1 := hs
    rw [hx] at ho
    have hh := sub_left_injective ho
    cases t <;> simp [place, hh, hx]

/-- A set of marks at one code. It may contain only a subset of the admissible positions. -/
structure Fiber (A : Layout B f) (K W : ℕ) (r : Fin n → Fin B) (D : Finset (Tag f n))
    (u : Tag f n → Mark) (Z : Finset (Tag f n → Mark)) : Prop where
  domain : ∀ z ∈ Z, z ∈ sample (A.domain K r) D
  fixed : ∀ z ∈ Z, code A.p W D z = u

theorem Fiber.determines (h : Fiber A K W r D u Z) {U : Finset (Endpoint f n)}
    (s : Bool) (hs : ∀ e : Fin f, (.inl e,s) ∈ U) :
    Block.Determines (ends D) U (ends (shifted f n)) Z (place A.p (A.w ∘ r)) := by
  rintro z hz z' hz' hzz ⟨e | e, t⟩ he hc
  · have hd : Sum.inl e ∈ D := (mem_over (g := Prod.fst)).1 he
    exact fine_eq _ (h.fixed z hz) (h.fixed z' hz') hd
      (hzz (.inl e,s) (mem_over.2 hd) (hs e)) t
  · exact (hc (by apply mem_over.2; exact mem_shifted)).elim

theorem Fiber.shift (h : Fiber A K W r D u Z) (hz : z ∈ Z) (a : Tag f n) :
    (z a).2.2 = (u a).2.2 := same_shift (h.domain z hz) (h.fixed z hz) _

theorem Fiber.injective (h : Fiber A K W r D u Z) (z) (hz : z ∈ Z) (z') (hz' : z' ∈ Z)
    (he : ∀ i ∈ ends D, place A.p (A.w ∘ r) z i = place A.p (A.w ∘ r) z' i) : z = z' := by
  funext a
  by_cases ha : a ∈ D
  · have ht : (z a).2.2 = (z' a).2.2 := (h.shift hz a).trans (h.shift hz' a).symm
    have hx := he (a,true) (mem_over.2 ha)
    have hy := he (a,false) (mem_over.2 ha)
    refine Prod.ext ?_ (Prod.ext ?_ ht)
    · cases a <;> simp [place, slide_eq, ht] at hx <;> exact hx
    · apply reflect_inj (p := A.p)
      cases a <;> simp [place, slide_eq, ht] at hy <;> exact hy
  · rw [(mem_sample.1 (h.domain z hz)).2 _ ha, (mem_sample.1 (h.domain z' hz')).2 _ ha]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box
end
