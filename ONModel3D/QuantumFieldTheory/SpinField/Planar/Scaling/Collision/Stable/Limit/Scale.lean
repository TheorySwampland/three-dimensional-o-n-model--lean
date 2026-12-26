module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Limit.Transfer

/-! Positive and negative insertions may be rescaled independently.
Factors from fixed labels multiply the two sides of the test, and
factors from optional labels change the source amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

open scoped ComplexConjugate

variable {I : Type} {W : I → Prop} {F : Data I}

def scaled (F : Data I) (r s : I → ℝ) : Data I :=
  fun p n => (((p.map r).prod * (n.map s).prod : ℝ) : ℂ) * F p n

def scaleFactor (r s : I → ℝ) (u : Factor I) : Factor I :=
  (↑(if u.2.1 then r u.2.2 else s u.2.2) * u.1, u.2)

theorem gen_scaled (F : Data I) (r s : I → ℝ) (l : List (Factor I)) (p n : List I) :
    gen (scaled F r s) l p n =
      (((p.map r).prod * (n.map s).prod : ℝ) : ℂ) * gen F (l.map (scaleFactor r s)) p n := by
  induction l generalizing p n with
  | nil => rfl
  | cons u l ih =>
    rcases u with ⟨a, _ | _, x⟩ <;>
      simp [gen, ih, scaleFactor] <;> ring

private theorem scale_nonneg {a b : ℝ} {z w : ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 ≤ (z * conj w).re) :
    0 ≤ ((a : ℂ) * z * conj ((b : ℂ) * w)).re := by
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  exact mul_nonneg (mul_nonneg ha hb) h

/-- Zero scaling is permitted, even when the same label occurs repeatedly. -/
theorem HalfPlane.scale (h : HalfPlane W F) (r s : I → ℝ)
    (hr : ∀ x, W x → 0 ≤ r x) (hs : ∀ x, W x → 0 ≤ s x) :
    HalfPlane W (scaled F r s) := by
  intro l p n hl hp hn x hx
  have hl' : Allowed W (l.map (scaleFactor r s)) := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨ha, hw⟩ := hl v hv
    refine ⟨?_, hw⟩
    rw [scaleFactor, Complex.re_ofReal_mul]
    exact mul_nonneg (ite_nonneg (hr _ hw) (hs _ hw)) ha
  have hprod (f : I → ℝ) (hf : ∀ i, W i → 0 ≤ f i) (m : List I) (hm : Good W m) :
      0 ≤ (m.map f).prod := by
    apply List.prod_nonneg
    intro y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    exact hf _ (hm _ hu)
  have h₁ := hprod r hr p hp
  have h₂ := hprod s hs n hn
  obtain ⟨hu, hv⟩ := h _ _ _ hl' hp hn x hx
  simp only [gen_scaled, List.map_cons, List.prod_cons]
  exact ⟨scale_nonneg (mul_nonneg (mul_nonneg (hr x hx) h₁) h₂) (mul_nonneg h₁ h₂) hu,
    scale_nonneg (mul_nonneg h₁ (mul_nonneg (hs x hx) h₂)) (mul_nonneg h₁ h₂) hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
end
