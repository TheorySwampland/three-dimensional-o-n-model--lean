module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Only the receiving support varies with the mark. The physical
image of each child keeps its previous center and dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}


open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Network Network.Flow
open Network.Flow.Slot (scale)
open Acceleration.Register (Geometry fine fine_center width_real source origin zoom
  position position_eq zoom_small zoom_period position_apart)

variable {κ : Type} {F : Frame κ} {a : ℕ}

theorem stays (v : Draw.Mark D) (hd : X ∈ D) (g : Geometry m H r u δ) (hX : Connected H X) (hx : x ∈ X) :
    ∃ y ∈ title m v X, ‖fine m r x - r • embed y‖ + (width m:ℝ)⁻¹ * u ≤ r*(1/2+δ) := by
  obtain ⟨y,hy,he⟩ := covered v hd hX g.positive.le m hx
  refine ⟨y,hy,?_⟩
  rw [fine_center g.step,← mul_add,inv_mul_le_iff₀ (width_real _)]
  have hm : (m:ℝ) ≤ width m/2 := by simp [width]; linarith
  linarith only [mul_le_mul_of_nonneg_left he g.step.le,g.room,mul_le_mul_of_nonneg_left hm g.step.le]

variable (g : Geometry m H r u δ) (h : Packet H D) (ha : (scale F a).val*u ≤ r*δ/10)

include g h ha in
theorem position_inside (v : Draw.Mark D) (hX : X ∈ D) (hx : x ∈ source m H D X) :
    ∃ y ∈ output m v, ‖position F a m H r D X x - r • embed y‖ +
      (zoom F a m H D X).val*u ≤ r*(1/2+δ) := by
  obtain ⟨z,hz,he⟩ := position_eq (h.connected X hX) hx F a r
  rw [he,zoom]
  split
  · rename_i hi
    have h₀ : X = {z} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hz)
      (by rw [hi.1,card_singleton])).symm
    refine ⟨Block.index 0 m z,subset_output m v hX ?_,g.replaced ha (Block.index_mem _ _ _)⟩
    rw [h₀,title_singleton (x := z) m v (h₀ ▸ hX)]
    exact mem_singleton_self _
  obtain ⟨y,hy,he⟩ := stays v hX g (h.connected X hX) hz
  exact ⟨y,subset_output m v hX hy,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
