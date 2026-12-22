module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror.Grid

/-! Use the existing short-dipole and transverse estimates on a patch containing both reflected tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror

open MeasureTheory Threshold Dipole Bridge
open NearLeg.Label NearLeg.Mirror
open Qualification (amplitude amplitude_pos)
open Dipole.Label (Far)
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y u v w : Site} {l r d : ℕ}
    {B C U δ : ℝ}

structure Patch (S : Set Site) (d r : ℕ) : Prop where
  pos : 0 < r
  small : r ≤ d
  spread : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Far (d+2*r) x y

variable {S : Set Site}

def Patch.domain (h : Patch S d r) : Domain where
  centers := S
  sites := {z | ∃ x ∈ S, lattice r x z ∧ dist z x ≤ r}
  zone := zone r
  self := fun _ _ => .inl rfl
  included := fun {_ _} hx hu => ⟨_,hx,zone_lattice hu,hu.dist_le⟩
  unique := fun {_ _ _} hx hy hu hv => Classical.byContradiction fun he =>
    far_ne (h.pos.trans_le h.small) (zone.cross hu hv (h.spread _ hx _ hy he)) rfl

theorem Patch.separate (h : Patch S d r) (hu : u ∈ h.domain.sites)
    (hv : v ∈ h.domain.sites) (he : u ≠ v) : Far r u v := by
  obtain ⟨x,hx,hx',hu⟩ := hu
  obtain ⟨y,hy,hy',hv⟩ := hv
  rcases eq_or_ne x y with rfl|hne
  · exact grid_far hx' hy' he
  have hs := h.spread x hx y hy hne
  rw [dist_comm] at hu
  unfold Far at *
  push_cast at hs
  linarith only [hs,hu,hv,dist_triangle x u y,dist_triangle u v y,
    (show (r:ℝ) ≤ d by exact_mod_cast h.small)]

theorem Patch.choice (h : Patch S d r) (t : Fin 3) : Choice h.domain (tip r t) :=
  fun x _ => ⟨.inr ⟨t,rfl⟩,far_ne h.pos (show Far r (tip r t x) x from (tip_dist ..).ge)⟩

theorem Patch.small_dipoles (h : Patch S d r) (hν : IsFreeBoundaryState betaChi ν)
    (hd : δ ≤ 1) (ha : axial ν d ≤ δ * axial ν r) (t : Fin 3) :
    Small ν h.domain (tip r t) (axial ν r) δ :=
  ⟨h.choice t,axial_pos hν _,hd,fun x _ => tip_axial hν r t x,
    fun x hx y hy he _ _ hu hv =>
      (magnetic hν (zone.cross hu hv (h.spread x hx y hy he))).trans ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror
end
