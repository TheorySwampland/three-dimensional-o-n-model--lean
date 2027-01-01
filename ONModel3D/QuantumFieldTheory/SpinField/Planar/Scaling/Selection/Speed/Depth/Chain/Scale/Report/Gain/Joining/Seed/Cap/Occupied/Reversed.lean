module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Deposit

/-! Run an actual activation account on either the single sphere or the
paired exterior. The initial data are integrals of the conditional letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory Critical
open Network Network.Flow
open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Scaling.Selection.Letter.Period.Magnetic (N)
open Translation (Tilt Positive)
open Translation.Reversal (evaluate)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : Tilt A} {τ : ℝ} {μ : FieldLaw 2} {B : Sensor (Field 2) A}

structure Reversed (T : Tilt A) (B : Sensor (Field 2) A) (μ : FieldLaw 2) (τ : ℝ) where
  κ : Type
  F : Frame κ
  W : Type
  [measured : MeasurableSpace W]
  η : Wide
  θ : Wide
  cost : ℝ
  registry : Record F W η θ cost T.zone
  sites : W → Finset Site
  finite : Measurable sites
  read : Reading W
  menu : ∀ s : Finset Site, (↥s → A) → N W
  atomic : ∀ s ⊆ T.zone, ∀ q, N.eval W (menu s q) (read θ 0) =
    ∫ ω, ∏ i : ↥s, (B.read ω i.val).mass (q i) ∂μ.toMeasure
  account : registry.Account (atoms T 1 T.zone (spread T menu) τ) sites finite read τ

attribute [instance] Reversed.measured

namespace Reversed

variable (d : Reversed T B μ τ)

def table := raw T d.menu d.registry d.sites d.finite d.read T.zone τ

theorem restore (hb : T.base = B.draw μ) (hp : Positive T τ) :
    T.partition τ = evaluate (τ:ℂ) d.table T.zone :=
  raw_partition T d.menu d.registry d.sites d.finite d.read (real_atoms hp)
    (fun s hs q => (d.atomic s hs q).trans (partial_atom hb hs q).symm) d.account

end Reversed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
