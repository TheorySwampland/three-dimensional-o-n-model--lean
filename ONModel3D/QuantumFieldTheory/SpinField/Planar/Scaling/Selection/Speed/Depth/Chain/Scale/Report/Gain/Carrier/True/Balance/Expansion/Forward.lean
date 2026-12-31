module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Adjacent

/-! Forward expansion of the actual one-step potentials on an arbitrarily large logarithmic panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference NonGaussian
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine grouped le_combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive Hilbert)
open Meet.Taylor (table)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Feedback (summed)
open Tier (Route average Respects)
open Spin.Drive (Adjacent)
open Real (log)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

def ForwardExpansion (ν : ProbabilityMeasure Ω) (δ₀ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (r : Route A (Word A m)), r.kernel = Meet.Terminal.rule hc 0 →
    ∀ β, Respects β K → ∀ κ : ℝ, ∀ hκ : 0 < κ, κ ≤ 1 →
    ∀ t M : ℕ, 2 ≤ t → 2 ≤ M → ∃ I J : ℕ, 1 ≤ I ∧ 1 ≤ J ∧
    ∀ d > (0:ℝ), ∀ D > (0:ℝ), ∀ e > (0:ℝ), ∀ b > (0:ℝ), ∀ u a : ℕ,
    ∀ C₀ > (0:ℝ), ∃ C ≥ C₀, ∃ e₀ > (0:ℝ), ∃ v : ℕ, ∃ η > (0:ℝ),
    ∀ (μ : Schedule) (p p' q q' : Letters A) (f f' g g' H : ∀ n, Word A n → ℝ)
      (_hp : Adjacent β K hκ μ r I d D p p' f f')
      (hq : Adjacent β K hκ μ r I d D q q' g g')
      {L : ℕ} (P : Sensor A 0 L) (O : Sensor A 0 (combine m L)) {δ : ℝ},
      δ ≤ δ₀ → Reported ν q P κ δ → Reported ν q' O κ δ →
      O = Tier.coarse (grouped P m) (Meet.Terminal.rule hc 0) → r.Valid (grouped P m) δ →
      ∀ y > (0:ℝ), y ≤ η → distance (2*J) a p q ≤ y →
      Invariant β H → Decays q (2*I) e y H →
      Couple.Shifts hq.base.homogeneous (2*I) b (y^(-(u:ℝ)))
        (summed q (Relative.variation p q (average β f) (average β g))-summed q H) →
      let N := ⌈C*(1-log y)⌉₊
      ApproxShifts hq.top.homogeneous (positive hq.top.lower hκ) M e₀
        (y^(-(v:ℝ))) (y^((t:ℝ)/2))
        (summed q' (Relative.variation p' q' (average β f') (average β g')) -
          advance hq.base.homogeneous (positive hq.base.lower hκ) hq.push (summed q H) -
          ∑ i ∈ Ico 1 t, (Hilbert.tests q').expand (box N)
            (potential hc (positive hq.base.lower hκ) N i H))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
