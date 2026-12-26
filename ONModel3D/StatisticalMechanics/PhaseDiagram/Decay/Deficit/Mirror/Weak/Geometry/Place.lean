module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry.Scale

/-! Comparison of actual endpoint positions with the pinned boxes. The normal bound is needed only on ordinary labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry

open Finset


variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b s X : ℝ} {r : Fin n → Fin B}
    {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

structure Placed (A : Layout B f) (W : ℕ) (D : Finset (Tag f n)) (ξ : Tag f n → Site)
    (x : Endpoint f n → Site) (X : ℝ) : Prop where
  normal : ∀ i, i.1 ∈ D → i.1 ∉ A.except n → |(x i 0 : ℝ) - A.p| ≤ W * close X
  tangent : ∀ i, i.1 ∈ D → ∀ c : Fin 3, c ≠ 0 →
    |(x i c : ℝ) - W * (ξ i.1 c:ℝ)| ≤ W * close X

theorem placed (hv : Room K b X) (hW : 1 ≤ W) (h : A.Good g W R k K ε b)
    (hz : z ∈ sample (Resample.pinned A K W r ξ) D) (hn : (∏ a ∈ D, A.coeff r a (z a)) ≠ 0) :
    Placed A W D ξ (place A.p (A.w ∘ r) z) X := by
  obtain ⟨hd,hp⟩ := Resample.pinned_mem.mp hz
  have ht : Position.Base A K W r D ξ z :=
    ⟨hd,hp,fun _ ha => .inl fun e => hn (prod_eq_zero ha e)⟩
  have h₀ := hv.offset W
  constructor
  · rintro ⟨a,t⟩ ha ho
    have h₁ := (ht.normal h ha ho t).2
    have h₂ := (Position.room_scale (le_refl (Position.room K b)) W).2.2
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr (Position.bounds h r a).2) (by positivity))
    have he : Sampling.rear A r z (a,t) 0 - A.p =
        -(place A.p (A.w ∘ r) z (a,t) 0 - A.p) := by
      simp only [Sampling.rear,reflect,Matrix.cons_val_zero]
      ring
    rw [he,abs_neg] at h₃
    refine le_trans ?_ h₀
    exact_mod_cast (show |place A.p (A.w ∘ r) z (a,t) 0 - A.p| ≤
      (Position.gap W (Position.room K b) : ℤ) by omega)
  · rintro ⟨a,t⟩ ha c hc
    rw [(Position.tangent_eq hc A r z a t).1]
    have h₁ := ht.tangent (a := a) h hW (le_refl (Position.room K b)) hc ha t
    refine le_trans ?_ h₀
    exact_mod_cast (show |Position.point z a t c - W * ξ a c| ≤
      (Position.gap W (Position.room K b) : ℤ) by omega)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry
end
