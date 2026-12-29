module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Iteration

/-! Use actual translates of one potential on each of the finitely
many normal layers. Only the tangential side length tends to
infinity here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (halfTurn)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

open Meet.Restart.Layer (shiftMap shiftMap_add shift_preserves)
open NonGaussian (betaChi)
open Low (Setup)

def atSite (x : regular v.fixed) (j : ℤ) (y : Tangent) :=
  shiftMap v.fixed v.homogeneous (site j y) x

theorem atSite_pair (x : regular v.fixed) (j k : ℤ) (y z : Tangent) :
    ⟪(atSite v x j y).val,(atSite v x k z).val⟫ = pair v x x (site (j-k) (y-z)) := by
  let E : Hilbert v.q →ₗᵢ[ℝ] Hilbert v.q :=
    MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ (Reference.shift (site k z))
      (shift_preserves v.homogeneous (site k z))
  have h := E.inner_map_map x.val
    (shiftMap v.fixed v.homogeneous (site (j-k) (y-z)) x).val
  change ⟪(atSite v x k z).val,(shiftMap v.fixed v.homogeneous (site k z)
    (shiftMap v.fixed v.homogeneous (site (j-k) (y-z)) x)).val⟫ = _ at h
  rw [← LinearMap.comp_apply,← shiftMap_add,← site_add,add_sub_cancel,add_sub_cancel] at h
  rw [real_inner_comm]
  exact h

def bulk (x : regular v.fixed) (L M : ℕ) :=
  ∑ j ∈ support L, weight L j • row M (atSite v x j)

theorem bulk_val (x : regular v.fixed) (L M : ℕ) :
    (bulk v x L M).val =
      ∑ j ∈ support L, weight L j • row M (fun y => (atSite v x j y).val) := by
  simp only [bulk,row,Submodule.coe_sum,Submodule.coe_smul_of_tower]

def Affordable (x : regular v.fixed) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ L : ℕ, 0 < L → ∀ᶠ M in atTop, ‖(bulk v x L M).val‖^2 ≤ C / (L:ℝ)

theorem affordable {x : regular v.fixed} (hz : HasSum (pair v x x) 0) {C : ℝ}
    (hc : 0 ≤ C) (hd : ∀ i, |pair v x x i| ≤ C / (1+‖i‖)^6) :
    Affordable v x := by
  obtain ⟨h₁,h₂,h₃⟩ := transfer hz hc hd
  unfold Affordable
  simp only [bulk_val]
  exact energy_area (F := fun j y => (atSite v x j y).val)
    (f := fun j y => pair v x x (site j y)) (atSite_pair v x) h₁ h₂ h₃

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {r : ℕ}

theorem small_bulk (s : Setup v r) (u : Fin r → ℝ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)
    (hz : s.Silent u) : Affordable v (s.potential u) := by
  obtain ⟨h,C,hC,hf⟩ := zero_frequency v s u hν hS hp hQ he hz
  exact affordable v h hC hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
