module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Mirror.Transverse

/-! All possible axial auxiliary sites are reserved at each center.
The transverse direction can therefore be chosen after the marked
points of the terminal two-center problem are known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label

open MeasureTheory Mirror
open Dipole.Label (Far)

def zone (r : ℕ) (x z : Site) : Prop := z = x ∨ ∃ t, z = tip r t x

structure Location (S : Set Site) (a b : Site) (d r : ℕ) : Prop where
  pos : 0 < r
  small : r ≤ d
  distinct : a ≠ b
  spread : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Far (d+2*r) x y
  left : ∀ x ∈ S, ∀ z, zone r x z → a ≠ z → Far r a z
  right : ∀ x ∈ S, Far (2*r) b x

variable {S : Set Site} {a b x y z u v : Site} {d r : ℕ}

theorem zone.dist_le (h : zone r x z) : dist z x ≤ r := by
  rcases h with rfl | ⟨t,rfl⟩
  · rw [dist_self]; positivity
  · exact (tip_dist ..).le

theorem zone.separate (hu : zone r x u) (hv : zone r x v) (hne : u ≠ v) : Far r u v := by
  rcases hu with rfl | ⟨i,rfl⟩ <;> rcases hv with rfl | ⟨j,rfl⟩
  · exact (hne rfl).elim
  · rw [Far,dist_comm,tip_dist]
  · rw [Far,tip_dist]
  · have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have ht := QFTInfra.LatticeMaximalCorrelation.coord_le_dist_zero
      (tip r i x - tip r j x) i
    rw [dist_zero_right,← dist_eq_norm,Pi.sub_apply,tip_coord hij,tip,Pi.add_apply,
      Pi.single_eq_same,add_sub_cancel_left,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at ht
    exact ht

theorem zone.boundary (h : zone r x z) (h₁ : Far (2*r) a x) : Far r a z := by
  have ht := h.dist_le
  unfold Far at *
  push_cast at h₁
  linarith only [ht,h₁,dist_triangle a z x]

theorem zone.cross (hu : zone r x u) (hv : zone r y v) (h : Far (d+2*r) x y) :
    Far d u v := by
  have hx := hu.dist_le
  have hy := hv.dist_le
  rw [dist_comm] at hx
  unfold Far at *
  push_cast at h
  linarith only [hx,hy,h,dist_triangle x u y,dist_triangle u v y]

theorem far_ne {s : ℕ} (hs : 0 < s) (h : Far s x y) : x ≠ y := by
  rintro rfl
  rw [Far,dist_self] at h
  exact (Nat.cast_pos.mpr hs).not_ge h

def localSites (S : Set Site) (a : Site) (r : ℕ) : Set Site :=
  {z | z = a ∨ ∃ x ∈ S, zone r x z}

namespace Location

variable (h : Location S a b d r)

def domain (h : Location S a b d r) : Domain where
  centers := S
  sites := insert b (localSites S a r)
  zone := zone r
  self := fun _ _ => .inl rfl
  included := fun {_ _} hx hz => .inr (.inr ⟨_,hx,hz⟩)
  unique := fun {_ _ _} hx hy hu hv => Classical.byContradiction fun he =>
    far_ne (h.pos.trans_le h.small) (zone.cross hu hv (h.spread _ hx _ hy he)) rfl

theorem choice (t : Fin 3) : Choice h.domain (tip r t) :=
  fun x _ => ⟨.inr ⟨t,rfl⟩,far_ne h.pos (show Far r (tip r t x) x from (tip_dist ..).ge)⟩

include h in
theorem not_far (hu : u ∈ localSites S a r) : u ≠ b := by
  rcases hu with rfl | ⟨x,hx,hz⟩
  · exact h.distinct
  · exact (far_ne h.pos (hz.boundary (h.right _ hx))).symm

include h in
theorem separated (hu : u ∈ localSites S a r) (hv : v ∈ localSites S a r) (hne : u ≠ v) :
    Far r u v := by
  rcases hu with rfl | ⟨x,hx,hu⟩ <;> rcases hv with rfl | ⟨y,hy,hv⟩
  · exact (hne rfl).elim
  · exact h.left _ hy _ hv hne
  · exact (h.left _ hx _ hu hne.symm).symm
  · rcases eq_or_ne x y with rfl | ht
    · exact hu.separate hv hne
    exact (hu.cross hv (h.spread _ hx _ hy ht)).mono h.small

theorem small_dipoles {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {δ : ℝ} (hd : δ ≤ 1)
    (ha : Threshold.axial ν d ≤ δ * Threshold.axial ν r) (t : Fin 3) :
    Small ν h.domain (tip r t) (Threshold.axial ν r) δ :=
  ⟨h.choice t,Threshold.axial_pos hν _,hd,fun x _ => tip_axial hν r t x,
    fun x hx y hy he _ _ hu hv =>
      (magnetic hν (zone.cross hu hv (h.spread x hx y hy he))).trans ha⟩

end Location
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label
end
