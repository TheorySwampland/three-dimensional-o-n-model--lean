module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Location

/-! Retain the representatives of the full packet when taking the active subfamily. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)

open Turn
open Draw (Mark output)
open Register (support width_real)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Slot (Mass)
open Raise (shrinkCost Covered Record)
open scoped Classical
variable {B M : Finset Site} {w : Mark D}
def Fits (m : ℕ) (u r δ : ℝ) (Y : Finset Site) (V : Finset (Finset Site)) :=
  ∀ x ∈ support V, ∃ y ∈ Y,
    ‖Register.fine m r x - r • embed y‖ + (width m:ℝ)⁻¹*u ≤ r*(1/2+δ)

include g in
theorem places (h : Packet H D) (hv : V ⊆ D) (w : Mark D) :
    Fits m u r δ (output m w) V := by
  intro x hx
  obtain ⟨X,hX,hx⟩ := Register.mem_support.mp hx
  obtain ⟨y,hy,he⟩ := Draw.stays w (hv hX) g.geometry (h.connected X (hv hX)) hx
  exact ⟨y,Draw.subset_output m w (hv hX) hy,he⟩

variable (hy : Fits m u r δ Y V) (hb : Covered m Y B)

def place : Support.Layout F (r*(1/2+δ)) (r*(1/2+δ)) r r
    (fun _ : Fin 1 => support V ∪ B) Y where
  scale _ := ⟨(width m:ℝ)⁻¹,inv_pos.mpr (width_real m)⟩
  center _ := 0
  small _ := inv_le_one_of_one_le₀ (by
    exact_mod_cast (show 1 ≤ width m from Stress.Fixed.Construction.Mesh.Root.Block.width_pos m))
  period _ := g.period
  inside _ x hx := by
    rw [add_zero]
    rcases mem_union.mp hx with h|h
    · obtain ⟨y,hh,he⟩ := hy x h
      exact ⟨y,hh,(add_le_add le_rfl (mul_le_mul_of_nonneg_left g.room
        (inv_pos.mpr (width_real m)).le)).trans he⟩
    have hp : Packet H ∅ :=
      ⟨fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩
    exact Raise.covers g hp (by simp [Register.output]) hb (mem_union_right _ h)
  apart i j hij := (hij (Subsingleton.elim i j)).elim

theorem place_cost :
    (place g hy hb).cost η.val = Real.exp η.val *
      shrinkCost F η (width m:ℝ)⁻¹ ^ (support V ∪ B).card := by
  rw [Support.Layout.cost,Fin.prod_univ_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
