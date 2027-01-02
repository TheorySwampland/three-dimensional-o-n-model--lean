module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Region

/-! On both retained layouts the physical bilinear form is exactly the registered pressure pairing after pushing the two measured rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Recovery.Seed (product_normal separate_eq)
open Slot (Local Mass)
open Pressure.Convolution (project)
open Observe (Account)
open QFTInfra.Foundation (Point)
open Quote (fineLoss fineLoss_pos)
open Mixed.Magnetic (mark)
open scoped Classical

variable {κ : Type} [Fintype κ] {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b u s U r C A Δ ξ B P ζ : ℝ} {c : Point 2} {M : Projection.Registration.Model F}
    {t : Mark.Book κ} {η θ : Wide} {hζ : 0 < ζ}
    {p : Grade.Raw l t η C A Δ} {v : Lens.View F c r}

variable {k n : ℕ} {hA : 1 ≤ G.protect} {hu : u < 1/2}
    {Z : Set (Point 2)} {D : ℝ} {L : Layout G u b n} {H : Layout G u b k}
    {ψ : Mass G b →L[ℝ] Mass G b →L[ℝ] ℝ}

omit [Fintype κ] in
theorem test_layout {T : Mass G b → ℝ} (hT : Tested T) (θ : Wide)
    (hA : 1 ≤ G.protect) (hu : u < 1/2) (L : Layout G u b n) :
    Letter.Period.Magnetic.Initial.Separate (fun x => T (L.product θ hA hu x)) := by
  obtain ⟨t,ht⟩ := hT
  simp only [ht]
  exact product_normal L θ hA hu t

theorem Priced.joint_layout (h : Priced l θ G b M) (a : Account p v M s U B ζ hζ)
    (hU : 0 < U) (hZ : ∀ z ∈ Z, margin F U r ≤ ‖z-c‖)
    (hL : Occupied.Exterior.Inside Z D L) (hH : Occupied.Exterior.Inside Z D H)
    (h₁ : ∀ z, Tested (ψ.flip z)) (h₂ : ∀ z, Tested (ψ z))
    (he : ∀ x y, ψ (Slot.point θ x) (Slot.point θ y) = row p v (margin F U r) (x,y))
    (X : Fin n → Mass G u) (Y : Fin k → Mass G u) :
    ψ (L.product θ hA hu X) (H.product θ hA hu Y) =
      h.joint a (L.product θ hA hu X) (H.product θ hA hu Y) := by
  let y := H.product θ hA hu Y
  refine separate_eq θ (test_layout (h₁ y) θ hA hu L)
    (test_layout (h.joint_left a y) θ hA hu L) ?_ X
  intro x
  let X₀ := L.product θ hA hu (Slot.point θ ∘ x)
  refine separate_eq θ (test_layout (h₂ X₀) θ hA hu H)
    (test_layout (h.joint_right a X₀) θ hA hu H) ?_ Y
  intro z
  dsimp only [X₀,Function.comp_def]
  rw [L.product_point,H.product_point,he]
  have hd := margin_pos F hU v.pos
  exact (h.joint_point a hU (retained_clear hA hd hZ hL x)
    (retained_clear hA hd hZ hH z)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
