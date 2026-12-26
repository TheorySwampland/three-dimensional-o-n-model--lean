module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position.Fine

/-! Projected spacing for high rows. The full first-box normal coordinate is needed only for exceptional marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position

open Finset

open Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {ρ u : ℕ} {c : Fin 3}

def shadow (A : Layout B f) (ξ : Tag f n → Site) (c : Fin 3) (a : Tag f n) (t : Bool) :=
  if a ∈ A.except n then project ξ c a t else ξ a c

variable {a : Tag f n}

theorem Base.projected (hz : Base A K W r D ξ z) (h : A.Good g W R k K ε b)
    (hw : 1 ≤ W) (hu : room K b ≤ u) (hc : c ≠ 0)
    (ha : a ∈ D) (t : Bool) :
    100 * |(diagonal c hc).ht (rear A r z (a,t)) -
      (A.p + W * shadow A ξ c a t)| ≤ 2*(gap W u:ℤ) := by
  have htan := hz.tangent h hw hu hc ha t
  rw [abs_eq_max_neg,mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 100)] at htan
  rw [diagonal_ht,(tangent_eq hc _ _ _ _ _).2,shadow,abs_eq_max_neg,
    mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 100)]
  split
  next he =>
    have h₁ := hz.distance h hw ha t 0
    rw [ite_eq_left he, show axis A.p 0 = A.p from rfl] at h₁
    have h₂ := (room_scale hu W).2.1
    have h₃ := hz.rear_zero a t
    have hh : (z a).2.2 = 0 := by
      obtain ⟨l,_,rfl⟩ := mem_map.1 he
      exact Box.no_shift hz.domain l
    rw [hh,mul_zero,sub_zero] at h₃
    have := abs_le.1 h₁
    cases t <;> simp only [project,Bool.false_eq_true,↓reduceIte,mul_sub,mul_add] at h₃ ⊢ <;>
      omega
  next he =>
    have h₁ := (hz.normal h ha he t).2.trans
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.2 (bounds h r a).2) (by positivity))
    have h₂ := (room_scale hu W).2.2
    have := abs_le.1 h₁
    omega

theorem Vacant.away (h : Vacant A D ξ c u a) {e : Tag f n} (he : e ∈ D)
    (hne : e ≠ a) (t : Bool) : 4*(u:ℤ) ≤ |ξ a c - shadow A ξ c e t| := by
  rw [shadow]
  split
  next hh => exact h.back e (mem_inter.2 ⟨he,hh⟩) t
  next => exact h.plain e he hne

theorem distant_clear (h : A.Good g W R k K ε b) (hw : 1 ≤ W) (hu : room K b ≤ u)
    (hc : c ≠ 0) (hρ : 4*ρ ≤ g) (hs : ∀ t ∈ F, Vacant A D ξ c u (.inl t))
    (hz : z ∈ fineBases A K W r ξ D F) (hp : Base A K W r D ξ z) :
    Clear (single n (S := F)) (Box.ends D) (singles n F)
      (rear A r z) (diagonal c hc) (center z (diagonal c hc)) (center z (diagonal c hc))
      (fun t => A.w (A.l t)) ρ := by
  have ht (t : ↥F) : Vacant A D ξ c u (left n F t) := hs t t.2
  apply fine_clear h hρ (fun t he => (hs t he).inside)
    (fun t he => by simpa [Layout.except] using (hs t he).ordinary)
    (.inr ⟨c,hc,rfl⟩) hz
  intro t j hj hne a
  have h₁ := hp.projected h hw hu hc (ht t).inside false
  rw [single_rear hz t,shadow,ite_eq_right (ht t).ordinary] at h₁
  have h₂ := hp.projected h hw hu hc hj a
  have h₃ := physical W ((ht t).away hj hne a)
  have ht₀ := (h.layers.depth (A.l t)).2
  have := (room_scale hu W).1
  rw [abs_eq_max_neg,mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 100)] at h₁ h₂
  rw [abs_eq_max_neg] at h₃
  rw [center,abs_eq_max_neg]
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position
end
