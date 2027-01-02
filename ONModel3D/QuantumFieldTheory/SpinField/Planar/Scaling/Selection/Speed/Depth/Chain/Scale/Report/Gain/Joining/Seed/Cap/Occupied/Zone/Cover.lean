module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone.Obstacle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Track the blocked region by occupied cells, even on levels with no newly attached graph. The cover follows the parent map without moving any old letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone

open Finset Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Atlas (Cell)
open Spherical.Pressure.Geometry (contact close)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {D : Set Atlas.Space}
    {m n b : ℕ} {A s : ℝ} {ha : 0 ≤ A} {g : Graph} {P S : Finset (Cell m)}

def Covers (D : Set Atlas.Space) {m : ℕ} (P : Finset (Cell m)) : Prop :=
  ∀ p ∈ D, ∃ i ∈ P, dist i.center p ≤ 4/(m:ℝ)

def Distant (M : Model F) (D : Set Atlas.Space) (s : ℝ) {m : ℕ} (S : Finset (Cell m)) : Prop :=
  ∀ i ∈ S, ∀ p ∈ D, M.radius*s < dist i.center p

theorem Covers.mono (h : Covers D P) (hs : P ⊆ S) : Covers D S := by
  intro p hp
  obtain ⟨i,hi,he⟩ := h p hp
  exact ⟨i,hs hi,he⟩

theorem Covers.up {P : Finset (Cell (n*b))} (h : Covers D P)
    (hn : 0 < n) (hb : 0 < b) (hb' : 4 ≤ b) :
    Covers D (P.image (Cell.parent hb)) := by
  intro p hp
  obtain ⟨i,hi,he⟩ := h p hp
  refine ⟨_,mem_image_of_mem (Cell.parent hb) hi,?_⟩
  refine (dist_triangle _ i.center _).trans ?_
  rw [dist_comm _ i.center]
  refine (add_le_add (Cell.parent_dist hb i) he).trans ?_
  have ht : 4 ≤ (b:ℝ) := by exact_mod_cast hb'
  rw [Nat.cast_mul]
  field_simp
  linarith only [ht]

theorem Distant.clear (h : Distant M D s S) (hg : M.Valid Cell.center s S g) : Clear M D g := by
  intro p hp i
  obtain ⟨x,hx,he⟩ := hg.2.2.2.2 i
  have ht := dist_triangle x.center (g.point i) p
  rw [dist_comm x.center (g.point i)] at ht
  linarith only [ht,h x hx p hp,he]

theorem Covers.fine (h : Covers D P) (hm : 0 < m)
    (hA : 3*M.radius ≤ A) (hR : 4 ≤ M.radius) (hS : (contact m A ha).Apart P S) :
    Distant M D (1/(m:ℝ)) S := by
  intro i hi p hp
  obtain ⟨k,hk,hk'⟩ := h p hp
  have he : A/(m:ℝ) < dist k.center i.center := lt_of_not_ge (hS k hk i hi)
  have hq : M.radius*(1/(m:ℝ)) + 4/(m:ℝ) ≤ A/(m:ℝ) := by
    field_simp
    linarith only [hA,hR]
  linarith only [hq,he,hk',dist_triangle_right k.center i.center p]

theorem Covers.coarse {P S : Finset (Cell (n*b))} (h : Covers D P)
    (hn : 0 < n) (hb : 4 ≤ b) (hA : 3*M.radius ≤ A) (hR : 4 ≤ M.radius)
    (hS : (Spherical.Pressure.Geometry.close n b A ha).Apart P S) :
    Distant M D ((1/(n:ℝ))/2) S := by
  intro i hi p hp
  obtain ⟨k,hk,hk'⟩ := h p hp
  have he : A/(3*n) < dist k.center i.center := lt_of_not_ge (hS k hk i hi)
  have hv : 4 ≤ (b:ℝ) := by exact_mod_cast hb
  have ht := (by norm_num : (0:ℝ)<4).trans_le hv
  have hq : M.radius*((1/(n:ℝ))/2) + 4/((n*b:ℕ):ℝ) ≤ A/(3*n) := by
    rw [Nat.cast_mul]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hA ht.le,
      mul_le_mul hR hv (by norm_num) M.radius_pos.le]
  linarith only [hq,he,hk',dist_triangle_right k.center i.center p]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone
end
