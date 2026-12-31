module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Physical

/-! The full centered potential comparison after replacing both representatives by their actual translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward

open Finset MeasureTheory Reference NonGaussian
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine grouped)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert positive)
open Chain.Scale.Report (distance)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (Route average Respects)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent)
open Actual.Update.Ring (Step Physical)
open Real (exp log)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η ε κ : ℝ} {A : Type}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A}

def Result (ν : ProbabilityMeasure Ω) (η : ℝ) (hc : Meet.Mixing.Interior K)
    (r : Route A (Word A m)) (β : Group3 →* Equiv.Perm A) (hκ : 0 < κ) (j M : ℕ) : Prop :=
    ∃ I J : ℕ, 1 ≤ I ∧ 1 ≤ J ∧
    ∀ d > (0:ℝ), ∀ D > (0:ℝ), ∀ e > (0:ℝ), ∀ b > (0:ℝ), ∀ u a : ℕ,
    ∃ e₀ > (0:ℝ), ∃ v : ℕ, ∃ ξ > (0:ℝ),
    ∀ (μ : Schedule) (p p' q q' : Letters A) (f f' g g' H H' : Layers A)
      (_hp : Adjacent β K hκ μ r I d D p p' f f')
      (hq : Adjacent β K hκ μ r I d D q q' g g')
      {L : ℕ} (P : Sensor A 0 L) (O : Sensor A 0 (combine m L)) {δ : ℝ},
      δ ≤ η → Reported ν q P κ δ → Reported ν q' O κ δ →
      O = Tier.coarse (grouped P m) (Meet.Terminal.rule hc 0) → r.Valid (grouped P m) δ →
      ∀ y > (0:ℝ), y ≤ ξ → Chain.Scale.Report.distance (2*J) a p q ≤ y →
      Invariant β H → Decays q (max (2*I) (Clip.order (Clip.length j) (2*M))) e y H →
      Couple.Shifts hq.base.homogeneous (2*I) b (y^(-(u:ℝ)))
        (summed q (Relative.variation p q (Tier.average β f) (Tier.average β g))-summed q H) →
      Couple.Shifts hq.top.homogeneous (max (2*I) (2*M)) b (y^(-(u:ℝ)))
        (summed q' (Relative.variation p' q' (Tier.average β f') (Tier.average β g'))-summed q' H') →
      ApproxShifts hq.top.homogeneous (positive hq.top.lower hκ) (2*M) e₀
        (y^(-(v:ℝ))) (y^j)
        (summed q' H' - advance hq.base.homogeneous (positive hq.base.lower hκ) hq.push (summed q H) -
          summed q' (∑ i ∈ range (Clip.length j-1), Field.source hc (positive hq.base.lower hκ)
            q' (i+1) H))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward
end
