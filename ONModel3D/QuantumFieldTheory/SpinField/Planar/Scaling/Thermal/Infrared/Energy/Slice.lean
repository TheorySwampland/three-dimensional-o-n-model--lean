module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Projection

/-! Disjoint energy intervals decouple in the heat pairing, including
rotated pairs with different external directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy

open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Geometry Stress.Insertion
open Stress.Insertion.Radial Filter MeasureTheory Matrix
open Trigonometric (Equivariant)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit align)
open Crossing.Mobius (point)
open scoped InnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p a b t : ℝ}
    {W : Submodule ℝ (Space G Δ)} {F : Point 2 → Space G Δ}
    {x y : Space G Δ} {Q : Tensor}

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

def project (a : ℝ) (F : Point 2 → Space G Δ) : Point 2 → Space G Δ :=
  cut hc hb a ∘ F

def piece (a b : ℝ) (F : Point 2 → Space G Δ) :=
  project hc hb b F - project hc hb a F

theorem upper (h : a ≤ b) (F : Point 2 → Space G Δ) (u : Point 2) :
    piece hc hb a b F u ∈ Band G Δ b :=
  (Band G Δ b).sub_mem (cut_mem hc hb b _) (band_mono h (cut_mem hc hb a _))

theorem lower (h : a ≤ b) (F : Point 2 → Space G Δ) (u : Point 2) :
    piece hc hb a b F u ∈ (Band G Δ a)ᗮ := by
  have hm := (Band G Δ a)ᗮ.sub_mem (cut_perp hc hb a (F u))
    (Submodule.orthogonal_le (band_mono h) (cut_perp hc hb b (F u)))
  rw [sub_sub_sub_cancel_left] at hm
  exact hm

theorem equivariant (a b : ℝ) (hf : Equivariant F) :
    Equivariant (piece hc hb a b F) := by
  intro Q hQ x hx
  simp only [piece,project,Pi.sub_apply,Function.comp_apply,map_sub,
    ← cut_frame hc hb _ hQ,hf Q hQ x hx]

theorem invariant (a b : ℝ) (hw : IsClosed (W : Set (Space G Δ)))
    (hW : ∀ r, UnitRadius r → ∀ z ∈ W, flow G Δ r z ∈ W)
    {v : Point 2} (hx : F v ∈ W) : piece hc hb a b F v ∈ W :=
  W.sub_mem (cut_invariant hc hb b hw hW hx) (cut_invariant hc hb a hw hW hx)

theorem split (a b : ℝ) (F : Point 2 → Space G Δ) (v : Point 2) :
    project hc hb b F v = project hc hb a F v + piece hc hb a b F v := by
  rw [piece,Pi.sub_apply,add_sub_cancel]

theorem square (h : a ≤ b) (F : Point 2 → Space G Δ) (v : Point 2) :
    ‖project hc hb b F v‖^2 = ‖project hc hb a F v‖^2 + ‖piece hc hb a b F v‖^2 := by
  have he : ⟪project hc hb a F v,piece hc hb a b F v⟫_ℝ = 0 :=
    lower hc hb h F v _ (cut_mem hc hb a _)
  rw [split hc hb a b,norm_add_sq_real,he]
  ring

include hc hb in
theorem disjoint (ht : UnitRadius t) {u v : Space G Δ}
    (hu : u ∈ Band G Δ a) (hv : v ∈ Band G Δ a)
    (hx : x ∈ (Band G Δ a)ᗮ) (hy : y ∈ (Band G Δ a)ᗮ) :
    ⟪u+x,flow G Δ t (v+y)⟫_ℝ =
      ⟪u,flow G Δ t v⟫_ℝ + ⟪x,flow G Δ t y⟫_ℝ := by
  have hh : ⟪u,flow G Δ t y⟫_ℝ = 0 := by
    rw [← flow_symm hc hb ht]
    exact hy _ (band_invariant hc hb ht a _ hu)
  have hi : ⟪x,flow G Δ t v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hx _ (band_invariant hc hb ht a _ hv)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,hh,hi,add_zero,zero_add]

theorem pairing (h : a ≤ b) (ht : UnitRadius t) (F : Point 2 → Space G Δ) (u v : Point 2) :
    ⟪project hc hb b F u,flow G Δ t (project hc hb b F v)⟫_ℝ =
      ⟪project hc hb a F u,flow G Δ t (project hc hb a F v)⟫_ℝ +
      ⟪piece hc hb a b F u,flow G Δ t (piece hc hb a b F v)⟫_ℝ := by
  rw [split hc hb a b,split hc hb a b F v]
  exact disjoint hc hb ht (cut_mem hc hb a _) (cut_mem hc hb a _)
    (lower hc hb h F u) (lower hc hb h F v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy
end
