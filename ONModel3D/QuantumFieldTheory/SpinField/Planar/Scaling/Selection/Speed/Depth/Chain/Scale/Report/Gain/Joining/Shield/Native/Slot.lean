module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Delivery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Location

/-! The marked graph occupies slot zero. Every other slot is placed in the coordinates of its own row before the common contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber)
open Acceleration.Register (Packet fine width_real)
open Acceleration.Cluster (Scheme)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (index width)
open Fair (SlotIndex append)
open Direct (Route Delivered parent)
open Translation.Packet (outside packets mem_packets)
open Precision.Circuit.Prune.Display (step)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m j k N : ℕ} {L : Finset SlotIndex} {i h : SlotIndex}
    {M₀ M B Z : Finset Site} {U : ℕ → Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a)

def start (M₀ : Finset Site) : SlotIndex := (0,M₀)

def slots (M₀ : Finset Site) (L : Finset SlotIndex) := insert (start M₀) L

def frame (m j : ℕ) (i : SlotIndex) : Sphere :=
  (0,step m (j-(i.1-1)))

def center (m j : ℕ) (r : ℝ) (i : SlotIndex) (x : Site) : Point 2 :=
  (frame m j i).2.val • (r • embed x)

def sizeAt (m j : ℕ) (u : ℝ) (i : SlotIndex) := (frame m j i).2.val*u

theorem mem_append {i : SlotIndex} :
    i ∈ slots M₀ (append L j T) ↔ i ∈ slots M₀ L ∨ ∃ X ∈ T, (j+1,X) = i := by
  simp only [slots,append,mem_insert,mem_union,mem_image,or_assoc]

theorem last_frame (m j : ℕ) (X : Finset Site) :
    frame m j (j+1,X) = (0,⟨1,one_pos⟩) := by
  simp [frame,Precision.Circuit.Prune.Display.step]

theorem start_frame (m j : ℕ) (M₀ : Finset Site) :
    frame m j (start M₀) = (0,step m j) := by
  simp [frame,start]

theorem small (m j : ℕ) (i : SlotIndex) : (frame m j i).2.val ≤ 1 :=
  pow_le_one₀ (inv_pos.mpr (width_real m)).le
    (inv_le_one_of_one_le₀ (by exact_mod_cast Stress.Fixed.Construction.Mesh.Root.Block.width_pos m))

include g in
theorem periodic (j : ℕ) (i : SlotIndex) :
    ∃ p : ℤ, (frame m j i).2.val = F.period^p := by
  obtain ⟨p,hp⟩ := g.period
  refine ⟨p * ((j-(i.1-1) : ℕ) : ℤ),?_⟩
  change ((width m : ℝ)⁻¹)^(j-(i.1-1)) = _
  rw [hp,zpow_mul,zpow_natCast]

theorem next_scale (hi : i.1 ≤ j+1) :
    (frame m (j+1) i).2.val = (width m:ℝ)⁻¹ * (frame m j i).2.val := by
  change ((width m:ℝ)⁻¹)^(j+1-(i.1-1)) = (width m:ℝ)⁻¹ * ((width m:ℝ)⁻¹)^(j-(i.1-1))
  rw [show j+1-(i.1-1) = j-(i.1-1)+1 by omega,pow_succ']

theorem next_center (hi : i.1 ≤ j+1) (x : Site) :
    center m (j+1) r i x = (width m:ℝ)⁻¹ • center m j r i x := by
  rw [center,center,next_scale hi,mul_smul]

theorem next_size (hi : i.1 ≤ j+1) :
    sizeAt m (j+1) u i = (width m:ℝ)⁻¹ * sizeAt m j u i := by
  rw [sizeAt,sizeAt,next_scale hi,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
