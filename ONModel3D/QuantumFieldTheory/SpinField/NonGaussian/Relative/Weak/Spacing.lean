module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Offset

/-! The original and shifted labels can each serve as the second
ordinary endpoint in the full-lattice bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)
open MeasureTheory NearLeg NearLeg.Mirror
open NearLeg.Label (Location Layout zone localSites far_ne)
open Dipole.Label (Far)
open Encounter

variable {x y u v t a : Site} {r d : ℕ} {P : List Site}

structure Spaced (P : List Site) (t : Site) (d r : ℕ) : Prop where
  pos : 0 < r
  le : r ≤ d
  spread : P.Pairwise (Far (d+2*r))
  last : ∀ x ∈ P, Far (2*r) t x

namespace Spaced

variable (s : Spaced P t d r)

include s in
theorem nodup : P.Nodup := s.spread.imp (fun h => far_ne (by have := s.pos; omega) h)

include s in
theorem apart (hx : x ∈ P) (hy : y ∈ P) (he : x ≠ y) : Far (d+2*r) x y := by
  have : Std.Symm (Far (d+2*r)) := ⟨fun _ _ => Far.symm⟩
  exact s.spread.set_pairwise hx hy he

include s in
theorem other (hx : x ∈ P) (hy : y ∈ P) (hu : dist u x ≤ r) (hv : dist v y ≤ r)
    (hne : x ≠ y) : Far d u v := cross hu hv (s.apart hx hy hne)

include s in
theorem leg (hx : x ∈ P) (hu : dist u x ≤ r) : Far r t u := by
  have hh := s.last x hx
  unfold Far at *
  push_cast at hh
  linarith only [hu,hh,dist_triangle t u x]

include s in
theorem inward (hx : x ∈ P) (hy : y ∈ P) (h : Offset r x u) : Far r u y := by
  rcases eq_or_ne x y with rfl|hne
  · exact h.dist.ge
  · exact (s.other hx hy h.dist.le (by rw [dist_self]; positivity : dist y y ≤ r) hne).mono s.le

include s in
theorem location (hx : x ∈ P) (ha : a = x ∨ Offset r x a) :
    Location {z | z ∈ P} a t d r := by
  have h : dist a x ≤ r := by
    rcases ha with rfl|h
    · rw [dist_self]; positivity
    exact h.dist.le
  refine ⟨s.pos,s.le,(far_ne s.pos (s.leg hx h)).symm,
    fun _ hy _ hz => s.apart hy hz,?_,fun _ hz => s.last _ hz⟩
  intro y hy z hz hn
  rcases eq_or_ne x y with rfl|he
  · rcases ha with rfl|hu
    · exact zone.separate (.inl rfl) hz hn
    exact hu.separate hz hn
  exact (s.other hx hy h hz.dist_le he).mono s.le

include s in
theorem outer (hx : x ∈ P) (hu : dist u x ≤ r) (hy : y ∈ P)
    (hne : x ≠ y) : ¬ zone r y u :=
  fun hz => far_ne (s.pos.trans_le s.le) (s.other hx hy hu hz.dist_le hne) rfl

end Spaced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
end
