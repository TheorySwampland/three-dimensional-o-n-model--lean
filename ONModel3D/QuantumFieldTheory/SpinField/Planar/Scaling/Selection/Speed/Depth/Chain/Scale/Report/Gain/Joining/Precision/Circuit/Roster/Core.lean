module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Step

/-! Every child used by a physical channel belongs to a parent registered by its fine component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster

open Finset Acceleration Turn
open Draw (Mark Marked output)
open Register (Packet Geometry lattice)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Calibration.Parent (Length address)
open Letter.Period.Magnetic.Report (zone tile)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {m a : ℕ} {H r u δ t : ℝ} {V W U A M Z B X Y : Finset Site}
    {D S T : Finset (Finset Site)} {p q : Marked}
    {x y z : Site} {i : Grid m} {J : Finset (Grid m)}

def Core (H : ℝ) (J : Finset (Grid m)) : Prop :=
  ∀ y, ∀ i ∈ J, dist (address y i) (Block.center 0 m y) + 54*H ≤ m

theorem core {κ : Type} {F : Network.Flow.Frame κ}
    (g : Cluster.Scheme F u r H δ m a) (l : Length F u r δ)
    (b : Calibration.Gap.Broad.Buffer F m u (Length.width F δ) t) :
    Core H (zone m t) := by
  intro y i hi
  have hh : ‖i.val‖ / (width m:ℝ) ≤ t := by
    rw [← Recovery.Layer.Match.Stair.norm_point]
    exact (mem_filter.mp hi).2
  have hu : t ≤ u := (le_add_of_nonneg_right
    (mul_nonneg (tile F m 1).property.le g.geometry.radius)).trans b.margin
  have ha := (div_le_iff₀ (Register.width_real m)).mp (hh.trans hu)
  have hb : 1/2+δ ≤ u/r := (le_div_iff₀ g.geometry.step).mpr (by rw [mul_comm]; exact g.room)
  have he : (width m:ℝ) = 2*m+1 := by simp [width]
  rw [address,Block.center,zero_add,dist_eq_norm,add_sub_cancel_left]
  linarith only [ha,hb,he,g.geometry.large,g.geometry.slack,
    mul_le_mul_of_nonneg_right l.edge (Register.width_real m).le]

theorem Core.receives (hJ : Core H J) (g : Geometry m H r u δ)
    (hp : Packet H p.1) (hi : i ∈ J) (hx : address y i ∈ Register.support p.1) :
    y ∈ output m p.2 := by
  obtain ⟨X,hX,hx⟩ := Register.mem_support.mp hx
  exact Draw.mem_output.mpr ⟨X,hX,Draw.reads p.2 hX (hp.connected X hX)
    g.positive.le hx (hJ y i hi)⟩

def coreSites (J : Finset (Grid m)) (Y : Finset Site) :=
  Y.biUnion fun y => J.image (address y)

theorem parent (h : x ∈ coreSites J Y) : Block.index 0 m x ∈ Y := by
  obtain ⟨y,hy,hi⟩ := mem_biUnion.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  have he : Block.index 0 m (address y i) = y := (Bundle.lattice m).same i y
  rw [he]
  exact hy

theorem Core.disjoint (hJ : Core H J) (g : Geometry m H r u δ)
    (hp : Packet H p.1) (hd : Disjoint (output m p.2) Y) :
    Disjoint (Register.support p.1) (coreSites J Y) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨y,hY,ha⟩ := mem_biUnion.mp hy
  obtain ⟨i,hI,rfl⟩ := mem_image.mp ha
  exact disjoint_left.mp hd (hJ.receives g hp hI hx) hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster
end
