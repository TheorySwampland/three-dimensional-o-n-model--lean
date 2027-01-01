module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Passage

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Trial

/-! The released residual depends continuously on every child.
 One collection of tests contains every applied exterior word,
reference probability and child variation. The resulting
correction is independent of all of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Finset Filter
open Slot (Mass Room)
open Letter.Period.Magnetic
open Report (Step zone)
open Packing (Grid)
open Recovery.Letter (Word)
open Precision.Activity (size residue sum_residue)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Ready (Phase Paid scaled_norm)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {m r : ℕ} {u v₀ t γ : ℝ} {η : Wide}

local notation "E" => Mass F u

variable (b : Buffer F m u v₀ t) (h : Room F u η γ) (o : F.Tables) (U : A → Mass F u)
    {K : Reference.Channel (width m) A} (hc : Meet.Mixing.Interior K)

variable {Θ : Type} [Fintype Θ] {Δ σ J C : ℝ}

def Regular (J C : ℝ) : Prop :=
  ∃ y : Solution b h o U hc J C, Continuous y.output

theorem regular_solution (S : Step F u Δ σ m A Θ) (hs : S.weights.Realizes K S.mark S.r)
    (g : Bundle A E m (Local.border m t) S.r)
    (hg : (g.adjustment S.weights).fee ≤ J)
    (hu : ∀ (T : Trial F u A m) i, g.Represents S.mark i (T.source i)
      ((table b h o U).base T) ((table b h o U).variation T i) ((table b h o U).test T))
    (hb : ∀ (p : Law A) (V : Children A E m) (y : ℝ), 0 ≤ y → (∀ i, size (V i) ≤ y) →
      size (g.output S.weights (fun i => residue p (V i))) ≤ C * y) :
    Regular b h o U hc J C := by
  refine ⟨⟨g.adjustment S.weights,hg,g.output S.weights,g.output_zero S.weights,hb,
    fun T => g.external hc hs T.probability T.children _ _ _ (hu T)⟩,?_⟩
  change Continuous (g.output S.weights)
  exact continuous_pi fun a => continuous_finsetSum _ fun i _ =>
    (g.release S.weights i a).continuous.comp (continuous_apply i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
