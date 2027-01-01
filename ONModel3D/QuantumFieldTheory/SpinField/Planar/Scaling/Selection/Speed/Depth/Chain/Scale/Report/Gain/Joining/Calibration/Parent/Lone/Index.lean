module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Full

/-! A complete child grid contains one distinguished center. Only its draw
can represent a vacant parent, and the uniform draw has total weight one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone

open Finset Network Network.Flow Acceleration
open Acceleration.Cluster (Scheme child child_output child_mem child_injective)
open Turn
open Draw (Marked Mark choices)
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Lift (marker marker_title)
open Precision.Circuit (Vacancy Full full_fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    {S : Finset (Finset Site)} {M : Finset Site} {z : Site} {i : Grid m}
    (g : Scheme F u r H δ m n)

def center (m : ℕ) : Grid m := ⟨0,Critical.mem_box_norm.mpr (by simp)⟩

theorem center_child (m : ℕ) (z : Site) : child z (center m) = {marker m z} := by
  simp only [center,child,marker,Block.center,zero_add,add_zero]

theorem vacant (hz : z ∈ M) (w : Mark (child z i)) :
    Vacancy m M w ∅ ↔ i = center m := by
  constructor
  · intro h
    have hh := h.2.1
    rw [sdiff_empty] at hh
    obtain ⟨y,_,he⟩ := mem_image.mp (hh (mem_singleton_self _))
    have hd : child y (center m) = child z i := by rw [center_child,he]; rfl
    have hy := congrArg (Register.output m) hd
    rw [child_output,child_output] at hy
    obtain rfl := singleton_injective hy
    exact child_injective m _ hd.symm
  · rintro rfl
    refine ⟨empty_subset _,?_,by simp⟩
    rw [sdiff_empty,center_child,singleton_subset_iff]
    exact mem_image_of_mem _ hz

include g in
theorem collect {E : Type} [AddCommMonoid E] [Module ℝ E] (hf : Full m {z} S)
    (f : Marked → E) (v : Grid m → E)
    (h : ∀ i (w : Mark (child z i)), f ⟨_,w⟩ = v i) :
    ∑ e ∈ (choices m H S {z}).filter (fun e => Register.size e.1 = 1), Draw.price e.1 • f e =
      ∑ i, v i := by
  rw [full_fiber g hf,Draw.fiber_one,sum_sigma,Cluster.children g,sum_image (child_injective m z).injOn]
  refine sum_congr rfl fun i _ => ?_
  change ∑ w : Mark (child z i), Draw.price (child z i) • f ⟨_,w⟩ = _
  simp only [h,← sum_smul,Draw.price_total (Register.mem_fiber.mp (child_mem g z i)).1.1,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone
end
