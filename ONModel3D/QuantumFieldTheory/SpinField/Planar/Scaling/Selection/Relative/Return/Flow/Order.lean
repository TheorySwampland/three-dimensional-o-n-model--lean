module

import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Payment

/-! The posterior second moment of any two tests is invariant
under changing the order in which the two reports are read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow

open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Stress.Fixed.Construction.Posterior.Precision
open Scaling.Equator.Window.Bridge (Channel)
open Scaling.Equator.Window.Bridge.Channel (Data extend)

variable {I E K L : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype K] [Fintype L]
    (A : Channel I K) (B : Channel I L) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

local notation "SpinSpace" => (I → Spin 2)

open MeasureTheory.Measure

def pairedSquare (F G : SpinSpace → ℝ) :=
  ∫ p, connected A g S F G p ^ 2 ∂(A.joint g S).toMeasure

theorem reorder (e : K ≃ L) (he : ∀ σ i, A.signal σ i = B.signal σ (e i))
    (F G : SpinSpace → ℝ) : pairedSquare A g S F G = pairedSquare B g S F G := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : L => ℝ) e
  let ψ := (MeasurableEquiv.refl SpinSpace).prodCongr φ
  have hp : MeasurePreserving ψ ((LeeYang.prior I 2).prod volume) ((LeeYang.prior I 2).prod volume) :=
    (MeasurePreserving.id (LeeYang.prior I 2)).prod
      (volume_measurePreserving_piCongrLeft (fun _ : L => ℝ) e)
  have hw (y : K → ℝ) (σ : SpinSpace) : A.full g y σ = B.full g (φ y) σ := by
    unfold Channel.full Heat.pdf
    congr 1
    refine Fintype.prod_equiv e _ _ fun i => ?_
    rw [he σ i,show φ y (e i) = y i from
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : L => ℝ) e y i]
  have hd (p : Data I K) : A.evidence g S p = B.evidence g S (ψ p) := by
    change A.evidence g S (p.1,p.2) = B.evidence g S (p.1,φ p.2)
    rw [A.evidence_eq,B.evidence_eq]
    simp_rw [hw]
  have hv (X : SpinSpace → ℝ) (p : Data I K) : A.value g S X p = B.value g S X (ψ p) := by
    rw [Channel.value,Channel.value,A.forecast_eq,B.forecast_eq,hd p]
    simp_rw [hw]
    rfl
  unfold pairedSquare
  rw [A.integral_joint,B.integral_joint,← hp.integral_comp']
  simp only [connected,hv,hd]

variable {J : Type} [Fintype J] (D : Channel I J)

theorem reverse (F G : SpinSpace → ℝ) :
    pairedSquare ((D.join A).join B) g S F G =
      pairedSquare ((D.join B).join A) g S F G := by
  let e := (Equiv.sumAssoc J K L).trans
    ((Equiv.sumCongr (Equiv.refl J) (Equiv.sumComm K L)).trans (Equiv.sumAssoc J L K).symm)
  refine reorder _ _ _ _ e ?_ _ _
  intro σ i
  rcases i with (i|i)|i <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end
