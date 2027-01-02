module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Original

/-! An interface to the finite reader that retains the exact
normalization of a prescribed set of true legs outside the last
registered panel. It applies to any remaining observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network TreeJet Critical
open Network.Flow (Frame)
open Network.Flow.Mark (Book Space Leg token)
open Selection.Reference (Expansion Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {m s j : ℕ} {U : ℤ → Expansion ℕ A X}

def Pinned (t : F.Tone) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (z : Point 2) (δ : ℝ) (T : Finset Signal.Mark)
    (L : Space Direction →ₗ[Direction] Direction) : Prop :=
  ∀ (p q : Leg) (c : Direction), p.1 = q.1 → δ < radius (p.1-z) →
    let d := Signal.step F j
    let u := lattice d (origin t) p
    let v := lattice d (origin t) q
    u ∈ T → v ∈ T → (∀ a, Lag.Puncture.original mark U s j x u a = c * Lag.Puncture.original mark U s j x v a) →
      ∀ Y, L (Y * token Direction p) = c * L (Y * token Direction q)

variable [Fintype κ]

theorem pinned (b : Book κ) (t : F.Tone) (z : Point 2) (r : Spacing) (n : ℕ)
    (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (S : Finset Site) (x : X) (a : Site)
    (T : Finset Signal.Mark) (Q : Model (↥S → A)) (Z : ℕ → Point 2 → Fin 2 → (↥S → A) → Direction) :
    Pinned t mark U s j x z (4 * (Signal.step F j * Relay.Layout.level F.ratio r n).val) T
      (reader Q (joint b t z r n j Z (Measure.pinned K g mark hb S x a T))) := by
  intro p q c he hz d u v hu hv h
  have hp : ¬ known F b z d r n p := fun ha => hz.not_ge (known_radius ha)
  have hq : ¬ known F b z d r n q := by
    intro ha
    apply hz.not_ge
    rw [he]
    exact known_radius ha
  refine product_factor Q ?_
  rw [joint,extend,extend,ite_eq_right hp,ite_eq_right hq]
  exact same_site K g mark hb S x a hu hv (congrArg
    (fun y => Collision.cell d (y-origin t)) he) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
