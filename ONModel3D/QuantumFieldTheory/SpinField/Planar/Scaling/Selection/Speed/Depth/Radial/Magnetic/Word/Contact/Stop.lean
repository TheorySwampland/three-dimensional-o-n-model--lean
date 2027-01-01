module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Placement

/-! The final recorded level is no later than the unshifted visit
when the quartic thickness absorbs the common support constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram Reference
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready scene)
open Survey (extentBox thickness shell Admissible Isolated Index)
open Seed (Stencil)
open Magnetic.Word.Cross (Place)
open Recovery.Layer.Band.Tree (extent)
open Selection.Return.Local.Digit.Hole (ancestor)
open QFTInfra.Foundation (radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Filter Finset
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {A : Type} [Fintype A]
    {b : Book κ} {t : F.Tone} {m g j k : ℕ} {K : Channel (width m) A}
    {ε : ℝ}

variable {w : List Signal.Mark}

theorem Parcel.stop (h : Parcel m g k j K w) (hb : 1 < width m) (hg : 0 < g)
    (hj : 1+11*width m < thickness 4 j) (i : Index w) :
    Survey.stop m g (thickness 4 j) (w.get i).2.1 + 1 ≤ j := by
  let t := Survey.stop m g (thickness 4 j) (w.get i).2.1
  have he := (Survey.dimensions hb hg h.gaps.2.1 (h.gaps.2.2.2 i).1).1
  have hv : (w.get i).2.1 ≤ extentBox m j := by exact_mod_cast (Survey.room h.inside i).2
  have ht : 1+11*width m ≤ g*thickness 4 j :=
    hj.le.trans (Nat.le_mul_of_pos_left _ hg)
  by_contra! hn
  have h₁ := Nat.pow_lt_pow_right hb hn
  have hs : extentBox m j < width m^(t+1) * (g*thickness 4 j) := by
    rw [extentBox,mul_comm (1+11*width m)]
    exact (Nat.mul_lt_mul_of_pos_right h₁ (by omega : 0 < 1+11*width m)).trans_le (Nat.mul_le_mul_left _ ht)
  exact hs.not_ge (he.trans hv)

theorem thick (m : ℕ) : ∀ᶠ j : ℕ in atTop, 1+11*width m < thickness 4 j ∧ 4 ≤ thickness 4 j := by
  filter_upwards [eventually_gt_atTop (1+11*width m),eventually_ge_atTop 4] with j hj hh
  have hp : 1 ≤ j := by omega
  have hu : j ≤ thickness 4 j := by
    rw [thickness,max_eq_right hp]
    exact le_self_pow₀ hp (by decide)
  exact ⟨hj.trans_le hu,hh.trans hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
