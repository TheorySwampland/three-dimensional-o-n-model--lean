module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Definition

/-! At a designated physical site the change of a single
reference unit is exactly the corresponding ratio of the two
lattice divisors. All other word factors are left arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow
open Network.Flow.Mark (Space Leg token)
open Selection.Reference (Expansion)
open QFTInfra.Foundation (Point radius)
open WordJet (Direction)
open PowerSeries (constantCoeff)
open scoped Classical

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {t : F.Tone} {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {s j m : ℕ} {x : X} {z : Point 2} {δ : ℝ} {T : Finset Signal.Mark}
    {L : Space Direction →ₗ[Direction] Direction} {a : ℤ}

theorem Pinned.change (h : Pinned t mark U s j x z δ T L) (p q : Leg)
    (he : p.1 = q.1) (hi : p.2.2 = q.2.2) (hz : δ < radius (p.1-z))
    (hp : lattice (Signal.step F j) (origin t) p ∈ T)
    (hq : lattice (Signal.step F j) (origin t) q ∈ T)
    (h₀ : ⌊p.2.1.val / (Signal.step F j).val⌋₊ = Ratio.distance F j a 0)
    (h₁ : ⌊q.2.1.val / (Signal.step F j).val⌋₊ = Ratio.distance F j a m)
    (hw : constantCoeff (Ratio.weight F mark U s j x a m) ≠ 0) :
    ∀ Y, L (Y * token Direction p) = Ratio.physical F mark U s j x a m *
      L (Y * token Direction q) := by
  refine h p q _ he hz hp hq ?_
  intro y
  simp only [Lag.Puncture.original,lattice,h₀,h₁,hi]
  exact (congrFun (Ratio.actual_change hw q.2.2 ()) (fun _ => y)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
