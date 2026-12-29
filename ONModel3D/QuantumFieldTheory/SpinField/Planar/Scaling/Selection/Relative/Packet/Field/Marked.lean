module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Accurate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Influence

/-! The normalized stationary experiment retains two sine probes.
The frequency and the requested approximation are fixed, in that
order, before taking the block width to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Critical MeasureTheory NonGaussian Filter Reference Stress
open Meet Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 site bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {Q : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p ψ : RealTest}

def marker (W : Reader (A × Tag.Bits)) (j : Fin 2) (ω : Field 2) :=
  (W.law ω).mean (Tag.mark j)

def Marked (Q : FieldLaw 2) (W : Reader (A × Tag.Bits)) (ψ : RealTest) (e ξ τ : ℝ) : Prop :=
  ∀ j : Fin 2, (∫ ω, |marker W j ω - e * Real.sin (ξ * ω (componentTest j ψ))|
    ∂(normalizedLaw Q).toMeasure) ≤ τ

theorem marker_measurable (W : Reader (A × Tag.Bits)) (j : Fin 2) : Measurable (marker W j) :=
  Finset.measurable_sum _ fun b _ => (W.measurable b).mul_const _

theorem marker_le (W : Reader (A × Tag.Bits)) (j : Fin 2) (ω : Field 2) :
    |marker W j ω| ≤ 1 := by
  refine ((W.law ω).abs_mean_le (Tag.mark j)).trans ?_
  simp only [Tag.abs_mark,Law.mean_const,le_refl]

variable [MeasurableSpace A] {c : Spacing} {q r : ℕ}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d τ freq : ℝ} {W : Reader (A × Tag.Bits)}

theorem marked (hg : 0 < gain Q) (h : Tag.Fits ν ε f R e d)
    (hc : (∫ ω, Variation (signed W (reader h ψ freq)) ω
      ∂(Q.map fun ω => c.val • ω).toMeasure) ≤ τ) :
    Marked Q (rebase Q c W) ψ e.val (freq*(c.val / gain Q)) τ := by
  let U := rebase Q c (reader h ψ freq)
  have he : (∫ ω, Variation (signed (rebase Q c W) U) ω ∂(normalizedLaw Q).toMeasure) ≤ τ := by
    have hm : Measurable (Variation (signed W (reader h ψ freq))) :=
      Finset.measurable_sum _ fun b _ => ((W.measurable b).sub
        ((reader h ψ freq).measurable b)).abs
    exact (Radial.normed_integral c hg hm).trans_le hc
  intro j
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (discrepancy_integrable (normalizedLaw Q) (rebase Q c W) U) (.of_forall fun ω => ?_)).trans he
  have hu : (U.law ω).mean (Tag.mark j) =
      e.val * Real.sin (freq*(c.val / gain Q) * ω (componentTest j ψ)) := by
    unfold U
    rw [rebase_law,Meet.Restart.Tagged.mark]
    simp only [smul_apply,smul_eq_mul,mul_assoc]
  refine le_trans (le_of_eq (congrArg (fun t => |marker (rebase Q c W) j ω - t|) hu.symm)) ?_
  simp only [marker,Law.mean,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [← sub_mul,abs_mul,Tag.abs_mark,mul_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
