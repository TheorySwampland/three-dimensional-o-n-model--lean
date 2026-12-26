module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position.Distant

/-! One ordinary high label isolated by depth. This includes a lone high label and a pair of incomparable depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position

open Finset

open Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {ρ u : ℕ} {c : Fin 3}

def band (K : ℕ) := 16*(8*K+2)

theorem band_ge (K : ℕ) : 16 ≤ band K := by unfold band; omega

structure Alone (A : Layout B f) (K : ℕ) (r : Fin n → Fin B) (D : Finset (Tag f n))
    (l : Fin f) : Prop where
  inside : Sum.inl l ∈ D
  ordinary : ∀ a ∈ D, a ∉ A.except n
  distant : ∀ a ∈ D, a ≠ Sum.inl l →
    band K * A.w (A.l l) ≤ depth A r a ∨ band K * depth A r a ≤ A.w (A.l l)

theorem axial_separation {w w' : ℕ} {x y p : ℤ}
    (hρ : 8*ρ ≤ w) (hx : p + w ≤ x) (hx' : x ≤ p + 2*(w:ℤ))
    (hy : w' ≤ |y - p|) (hy' : |y - p| ≤ (8*(K:ℤ) + 2)*w')
    (he : band K * w ≤ w' ∨ band K * w' ≤ w) :
    w + 4*(ρ:ℤ) ≤ |2*x - 2*y| := by
  rw [abs_eq_max_neg] at hy ⊢
  have := abs_le.1 hy'
  rcases he with he | he
  · have := (Nat.mul_le_mul_right w (band_ge K)).trans he
    omega
  · have hh : 16*((8*(K:ℤ)+2)*w') ≤ w := by
      rw [← mul_assoc]
      unfold band at he
      exact_mod_cast he
    omega

variable {l : Fin f}

theorem Alone.regular (hl : Alone A K r D l) : l ∉ A.T := by
  simpa [Layout.except] using hl.ordinary _ hl.inside

theorem Alone.clear (hl : Alone A K r D l) (h : A.Good g W R k K ε b) (hρ : 8*ρ ≤ g)
    (hz : z ∈ fineBases A K W r ξ D {l}) (hp : Base A K W r D ξ z) :
    Clear (single n (S := {l})) (Box.ends D) (singles n {l})
      (rear A r z) (.axis 0) (center z (.axis 0)) (center z (.axis 0))
      (fun t => A.w (A.l t)) ρ := by
  refine fine_clear_by h (by omega) (by simpa using hl.inside)
    (by simpa using hl.regular) (.inl rfl) hz ?_
  rintro ⟨t,ht⟩ a ha he j
  obtain rfl : t = l := mem_singleton.1 ht
  rw [ite_eq_right (by simp)]
  obtain ⟨hx,hx',_⟩ := mem_front₀.1 (hp.ordinary h hl.inside (hl.ordinary _ hl.inside) true)
  obtain ⟨hy,hy'⟩ := hp.normal h ha (hl.ordinary _ ha) j
  exact axial_separation (hρ.trans (h.layers.depth (A.l t)).1) hx
    (show point z (Sum.inl t) true 0 ≤ A.p + 2*(A.w (A.l t):ℤ) by
      change _ ≤ A.p + ((2*A.w (A.l t):ℕ):ℤ) at hx'
      push_cast at hx'
      exact hx') hy hy' (hl.distant a ha he)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position
end
