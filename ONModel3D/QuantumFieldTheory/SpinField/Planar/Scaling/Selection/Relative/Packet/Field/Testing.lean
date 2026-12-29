module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Functions
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Iterated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel.Realization

/-! All bounded signed perturbations in a larger strict subcell
are tested by the finite magnetic-window estimates. The sine marker
only needs the discrepancy of the full table at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Critical MeasureTheory Filter Stress NonGaussian Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Smooth.Exterior (information_mono)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Tagged
open Recovery.Letter
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {m : ℕ}
    {Δ a u δ : ℝ} {φ : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {W U : Reader A}

theorem approximates (hμ : ConformalLaw μ Δ) (ho : Interaction.OrthogonalLaw μ)
    (ha : a < 1/2) (φ : Group3 →* Equiv.Perm A) : Approximates μ a φ := by
  intro P hi he
  obtain ⟨X,hX,h₁,h₂⟩ := functions hμ ho ha hi (φ := φ) he
  exact ⟨X,fun n => ⟨hX n,h₁ n⟩,h₂⟩

theorem Inside.mono (hi : Inside W a) (hu : a ≤ u) : Inside W u :=
  fun b => (hi b).mono (information_mono fun _ hx => le_trans hx hu) le_rfl

theorem Margin.mono (hi : Margin K a) (hu : a ≤ u) : Margin K u :=
  fun x y h => hi x y fun i h' =>
    h i (h'.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)))

theorem Realizes.contraction [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (hw : Realizes μ Δ K q W a) (hμ : ConformalLaw μ Δ) (ho : Interaction.OrthogonalLaw μ)
    (he : Symmetry.Almost φ μ W) (hk : Symmetry.Compatible φ K) (hc : Symmetry.Cell K)
    (ht : Trial μ Δ K φ U δ) (hn : Near μ U δ W) (hu : a ≤ u) (hu' : u < 1/2) :
    Contraction μ u φ (G Δ K W) :=
  ht.contraction hμ (approximates hμ ho hu' φ) hu'.le (hw.inside.mono hu)
    he (hw.margin.mono hu) hk hc hn hw.positive

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    [MeasurableSpace A] {q r : ℕ}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ψ : RealTest} {e : Tag.Gain} {ε d freq : ℝ} {h : Tag.Fits ν ε f R e d}
    {P : Reader (A × Tag.Bits)}

theorem Near.marker (hn : Near μ (reader h ψ freq) δ P) :
    (∫ ω, |(P.law ω).mean (Tag.mark 0) - e.val *
      Real.sin (freq * ω (componentTest 0 ψ))| ∂μ.toMeasure) < δ := by
  refine lt_of_le_of_lt (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (discrepancy_integrable μ P (reader h ψ freq)) (.of_forall fun ω => ?_)) hn
  refine le_trans (le_of_eq (congrArg (fun t => |(P.law ω).mean (Tag.mark 0) - t|)
    (mark h ψ freq ω 0).symm)) ?_
  simp only [Law.mean,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [← sub_mul,abs_mul,Tag.abs_mark,mul_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
