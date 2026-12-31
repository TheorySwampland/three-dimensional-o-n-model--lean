module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An isolated singleton uses the delayed replacement at its old
center. Every other input retains its original graph, with only
the common change from child to parent units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Critical (Spacing)
open Network Network.Flow
open Network.Flow.Slot (scale scale_lattice scale_le_one)

variable {κ : Type} {F : Frame κ} {a : ℕ}

def source (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (X : Finset Site) :=
  if Isolated m H D X then ({0} : Finset Site) else X

def origin (m : ℕ) (H r : ℝ) (D : Finset (Finset Site)) (X : Finset Site) :=
  if Isolated m H D X then fine m r (anchor X) else 0

def zoom (F : Frame κ) (a m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (X : Finset Site) : Spacing :=
  if Isolated m H D X then scale F a else ⟨(width m:ℝ)⁻¹,inv_pos.mpr (width_real m)⟩

def position (F : Frame κ) (a m : ℕ) (H r : ℝ) (D : Finset (Finset Site)) (X : Finset Site)
    (x : Site) := (zoom F a m H D X).val • (r • embed x) + origin m H r D X

theorem position_eq (hX : Connected H X) (hx : x ∈ source m H D X)
    (F : Frame κ) (a : ℕ) (r : ℝ) :
    ∃ z ∈ X, position F a m H r D X x = fine m r z := by
  by_cases h : Isolated m H D X
  · rw [source,ite_eq_left h,mem_singleton] at hx
    exact ⟨_,anchor_mem hX.1,by rw [position,hx,map_zero,smul_zero,smul_zero,
      zero_add,origin,ite_eq_left h]⟩
  rw [source,ite_eq_right h] at hx
  exact ⟨_,hx,by simp only [position,origin,zoom,ite_eq_right h,add_zero,fine]⟩

theorem zoom_small (F : Frame κ) (a m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (X : Finset Site) :
    (zoom F a m H D X).val ≤ 1 := by
  rw [zoom]
  split
  · exact scale_le_one F a
  exact inv_le_one_of_one_le₀ (by exact_mod_cast width_pos m)

theorem zoom_period (hb : ∃ p : ℤ, (width m:ℝ)⁻¹ = F.period^p)
    (a : ℕ) (H : ℝ) (D : Finset (Finset Site)) (X : Finset Site) :
    ∃ p : ℤ, (zoom F a m H D X).val = F.period^p := by
  rw [zoom]
  split
  · exact ⟨_,scale_lattice F a⟩
  exact hb

variable (g : Geometry m H r u δ) (h : Packet H D) (ha : (scale F a).val*u ≤ r*δ/10)

include g ha in
theorem radius_le (D : Finset (Finset Site)) (X : Finset Site) :
    (zoom F a m H D X).val*u ≤ r*δ := by
  rw [zoom]
  split
  · exact ha.trans (by linarith only [mul_pos g.step g.slack])
  exact g.reduced

include g h ha in
theorem position_inside (hX : X ∈ D) (hx : x ∈ source m H D X) :
    ∃ y ∈ output m D, ‖position F a m H r D X x - r • embed y‖ +
      (zoom F a m H D X).val*u ≤ r*(1/2+δ) := by
  obtain ⟨z,hz,he⟩ := position_eq (h.connected X hX) hx F a r
  rw [he,zoom]
  split
  · rename_i hi
    have h₀ : X = {z} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hz)
      (by rw [hi.1,card_singleton])).symm
    refine ⟨Block.index 0 m z,subset_output m hX ?_,g.replaced ha (Block.index_mem _ _ _)⟩
    rw [h₀,title_singleton]
    exact mem_singleton_self _
  obtain ⟨y,hy,he⟩ := g.stays (h.connected X hX) hz
  exact ⟨y,subset_output m hX hy,he⟩

include g h ha in
theorem position_apart (hX : X ∈ D) (hY : Y ∈ D) (hne : X ≠ Y)
    (hx : x ∈ source m H D X) (hy : y ∈ source m H D Y) :
    (zoom F a m H D X).val*u + (zoom F a m H D Y).val*u ≤
      ‖position F a m H r D X x-position F a m H r D Y y‖ := by
  obtain ⟨x',hx',he⟩ := position_eq (h.connected X hX) hx F a r
  obtain ⟨y',hy',he'⟩ := position_eq (h.connected Y hY) hy F a r
  rw [he,he']
  have hb := add_le_add (radius_le g ha D X) (radius_le g ha D Y)
  rw [← two_mul] at hb
  by_cases hi : Isolated m H D X
  · exact hb.trans (g.spare (hi.2 _ hY hne _ hx' _ hy'))
  by_cases hj : Isolated m H D Y
  · rw [norm_sub_rev]
    exact hb.trans (g.spare (hj.2 _ hX hne.symm _ hy' _ hx'))
  rw [zoom,zoom,ite_eq_right hi,ite_eq_right hj]
  exact g.original (h.apart _ hX _ hY hne _ hx' _ hy')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
