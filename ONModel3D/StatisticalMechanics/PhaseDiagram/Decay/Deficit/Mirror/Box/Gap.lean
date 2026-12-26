module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.End

/-! A common mirror gap for every endpoint, including the nonzero translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box

open Finset

variable {f n : ℕ} {D : Finset (Tag f n)}

variable {B g W R k K : ℕ} {ε b : ℝ} {A : Layout B f} {r : Fin n → Fin B}
  {z : Tag f n → Mark}

theorem no_shift (hz : z ∈ sample (A.domain K r) D) (e : Fin f) :
    (z (.inl e)).2.2 = 0 := by
  by_cases he : Sum.inl e ∈ D
  · have h : z (.inl e) ∈ fineSet (A.V e) := (mem_sample.1 hz).1 _ he
    exact mem_singleton.1 (mem_product.1 (mem_product.1 h).2).2
  · rw [(mem_sample.1 hz).2 _ he]
    rfl

theorem fine_depth (h : A.Good g W R k K ε b) {e : Fin f} {x : Site} (hx : x ∈ A.V e) :
    A.p + g ≤ x 0 := by
  by_cases he : e ∈ A.T
  · exact (mem_front₀.1 ((h.exceptional e he).2.2.1 hx)).1
  · exact le_trans (add_le_add_right (Int.ofNat_le.2 (h.layers.depth (A.l e)).1) _)
      (mem_front₀.1 (h.layers.range _ ((h.ordinary e he).2.2.1 hx))).1

private theorem shift_gap {p m : ℤ} {x y : Site} {w : ℕ} (hw : g ≤ w)
    (hx : x ∈ front₀ p w (2*w) R) (hy : y ∈ front₀ p w (2*w) R) (t : Bool) :
    let X := (slide (8*w*m) (if t then x else reflect p y)) 0
    let Q := 0 < m ∨ (m = 0 ∧ t = true)
    (Q → p + g ≤ X) ∧ (¬Q → X ≤ p - g) := by
  obtain ⟨hx₁, hx₂, -⟩ := mem_front₀.1 hx
  obtain ⟨hy₁, hy₂, -⟩ := mem_front₀.1 hy
  have hp (hm : 0 < m) : 8*(w:ℤ) ≤ 8*w*m := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (show 0 ≤ 8*(w:ℤ) by omega)
  have hn (hm : m < 0) : 8*(w:ℤ)*m ≤ -(8*w) := by
    simpa using mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (show 0 ≤ 8*(w:ℤ) by omega)
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have := hn hm
    cases t <;> simp [slide, reflect] <;> omega
  · cases t <;> simp [slide, reflect] <;> omega
  · have := hp hm
    cases t <;> simp [slide, reflect] <;> omega

theorem gap (h : A.Good g W R k K ε b) (hz : z ∈ sample (A.domain K r) D) :
    Block.Gap (ends D) (front z) A.p g (place A.p (A.w ∘ r) z) := by
  rintro ⟨e | e, t⟩ hi
  · have ho : z (.inl e) ∈ fineSet (A.V e) := (mem_sample.1 hz).1 _ ((mem_over (g := Prod.fst)).1 hi)
    have hx := fine_depth h (mem_product.1 ho).1
    have hy := fine_depth h (mem_product.1 (mem_product.1 ho).2).1
    cases t <;> simp [mem_front, no_shift hz, place, reflect] <;> omega
  · have ho : z (.inr e) ∈ coarseSet K (A.S (r e)) := (mem_sample.1 hz).1 _ ((mem_over (g := Prod.fst)).1 hi)
    simp only [mem_front]
    exact shift_gap (m := (z (.inr e)).2.2) (h.layers.depth _).1
      (h.layers.range _ (mem_product.1 ho).1) (h.layers.range _ (mem_product.1 (mem_product.1 ho).2).1) t

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box
end
