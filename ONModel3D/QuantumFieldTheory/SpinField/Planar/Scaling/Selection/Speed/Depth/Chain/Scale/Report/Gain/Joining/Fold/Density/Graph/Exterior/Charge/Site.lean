module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Forcing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Packet

/-! The local comparison uses the same center and time as the reader. The Jacobian belongs to the physical side, and the inverse volume of the selected sphere belongs to the packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter Network Critical WordJet
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Network.Flow.Mark (Space Book)
open Selection.Path.Series (Family)
open Meet.Resolvent (Sequence)
open Meet (window depth PositiveScale)
open QFTInfra.Foundation (Point radius)
open PowerSeries (coeff)
open scoped Classical Topology

variable {κ X A : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w : ℕ → ℝ} {o : F.Tables} {α : Wide} {b : Book κ} {N : Tuning κ}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048


open Reconcile.Dynamic (dual state)

def sample (F : Frame κ) (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (b : Book κ) (L : Space Direction →ₗ[Direction] Direction) (s J : ℕ)
    (x y : X) (g : Sphere) (i : ℕ) (c : Option (Fin F.ends.count)) (j : ℕ) (z : Point 2) :=
  g.2.val^3 * Measured.Input.signed F mark U V s J x y g
    (state b L (dual b L) F (scene F c g j)) i (g.1 + g.2.val • z)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {H : Flow.Family → ℝ}
    {s₀ : F.Solvable ι N r o H} {U₀ : Family ℕ X (X →L[ℝ] (ι → ℝ))}

def Sites (l : Filter ℕ) (w : ℕ → ℝ) (s₀ : F.Solvable ι N r o H)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (b : Book κ) (α : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (q : Family ℕ X (Table.Map F.Tone))
    (U₀ : Family ℕ X (X →L[ℝ] (ι → ℝ))) : Prop :=
  ∀ k M : ℕ, ∃ C ≥ (1:ℝ), ∃ m : ℕ, ∀ᶠ B : ℕ in atTop, ∀ᶠ b₀ : ℕ in atTop,
    ∀ᶠ D : ℕ in atTop, ∀ᶠ s in l, ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ a : Recovery.Reader w b o α R q s (depth w D s) k m B C x, ∀ n ≥ k, ∀ i ≤ k,
    ∀ t : ℤ, |(t:ℝ)| ≤ (B:ℝ) * window w s → ∀ c, ∀ j < depth w B s,
    (scene F c Frame.unit j).1 ≠ 0 → ∀ z ∈ region F N c j,
      let p := hull F N c j z
      |sample F mark U V b a.L s (depth w D s) x y (a.z,F.tone t) i c j z -
        (p.2.2.val^3)⁻¹ * coeff i (Term.packet s₀ α R q U₀ s n x y t (depth w b₀ s) p)| ≤
          (p.2.2.val^3)⁻¹ * w s^M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
