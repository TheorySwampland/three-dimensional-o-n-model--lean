module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position.Space

/-! A vacant tangent coordinate separates the two-end slabs for all retained coarse labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position

open Finset

open Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {ρ u : ℕ} {c : Fin 3}

def lower (W : ℕ) (ξ : Tag f n → Site) (c : Fin 3) {S : Finset (Fin n)} (t : ↥S) :=
  2 * (W * ξ (right f S t) c) - 4*(W:ℤ)

def upper (W : ℕ) (ξ : Tag f n → Site) (c : Fin 3) {S : Finset (Fin n)} (t : ↥S) :=
  2 * (W * ξ (right f S t) c) + 4*(W:ℤ)

theorem coarse_clear (h : A.Good g W R k K ε b) (hw : 1 ≤ W) (hu : room K b ≤ u)
    (hc : c ≠ 0) (hρ : ρ ≤ W) (hs : ∀ t ∈ S, Vacant A D ξ c u (.inr t))
    (hz : Base A K W r D ξ z) :
    Clear (pair f (S := S)) (Box.ends D) (pairs f S)
      (place A.p (A.w ∘ r) z) (.axis c) (lower W ξ c) (upper W ξ c)
      (fun _ => gap W u) ρ := by
  have hroom := (room_scale hu W).1
  refine ⟨fun t => ?_,?_,?_,?_⟩
  · unfold lower upper
    omega
  · rintro t ⟨a,v⟩ ha
    obtain rfl : a = right f S t := mem_pair.1 ha
    change lower W ξ c t ≤ 2*place A.p (A.w ∘ r) z (right f S t,v) c ∧
      2*place A.p (A.w ∘ r) z (right f S t,v) c ≤ upper W ξ c t
    rw [(tangent_eq hc _ _ _ _ _).1]
    have := abs_le.1 (hz.coarse_tangent h hw hc (hs _ t.2).inside v)
    unfold lower upper
    rw [right_apply]
    omega
  · intro t j hne
    have he : right f S j ≠ right f S t := (right f S).injective.ne (Ne.symm hne)
    have hl : 4*(gap W u:ℤ) ≤ |(W:ℤ)*ξ (right f S t) c - W*ξ (right f S j) c| :=
      physical W ((hs _ t.2).plain _ (hs _ j.2).inside he)
    rw [abs_eq_max_neg] at hl
    unfold lower upper
    omega
  · rintro t ⟨a,v⟩ ha he
    have hd : a ∈ D := mem_over.1 ha
    have hne : a ≠ right f S t := fun e => he (mem_pairs.2 ⟨t,mem_pair.2 e⟩)
    have hl : 4*(gap W u:ℤ) ≤ |(W:ℤ)*ξ (right f S t) c - W*ξ a c| :=
      physical W ((hs _ t.2).plain _ hd hne)
    rw [abs_eq_max_neg] at hl
    have hp := hz.tangent h hw hu hc hd v
    rw [abs_eq_max_neg] at hp
    have hj : (Normal.axis c).ht (place A.p (A.w ∘ r) z (a,v)) = 2 * point z a v c :=
      congrArg (fun q : ℤ => 2*q) (tangent_eq hc _ _ _ _ _).1
    rw [hj]
    unfold lower upper
    omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position
end
