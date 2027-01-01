module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Normalized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Ordinary

/-! Identify the constant term of every cylinder observation directly with the actual terminal reader law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset Reference Critical
open Slot (Mass)
open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Report (Step vacuum)
open Letter.Period.Magnetic.Recovery
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical
variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ : ℝ} {m : ℕ} {θ : Wide}
    {S : Step F u Δ σ m A Θ} {K : Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A} {o : F.Tables}
    {Y : A → Mass F u} {X : Table.Map F.Tone → A → Mass F u}
    (ht : S.η = θ)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Letter.Packet.Field (rebase)
open Letter.Packet.Field.Symmetry (Covariant)
open Letter.Packet.Sensor (Approaches step)
variable {Q : FieldLaw 2} {c : Spacing}
    {T U : Reader A} {q : ℝ} {g : Letter.Period.Magnetic.Initial.Layout F u q}
    (s : Letter.Packet.Field.Radial.System Q Δ)
    (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ha : Advances S θ S.protect S.region.small o K (Orbit.project ρ))
    (hX : S.Branch (Orbit.project ρ) (Orbit.project ρ Y) X)
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ)
    (hr : Represents g θ Δ Y (rebase Q c U)) (hcov : Covariant ρ (rebase Q c U))
    (hT : ∃ W, T = rebase Q c W ∧
      Approaches (Q.map fun ω => c.val • ω) (fun j => (step Δ K)^[j] U) W)

include ht s hc hk hi ha hX hw hr hcov hT
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial.Place (Valid)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem frequency (hp : 0 < u) (he : S.op.base = F.slice o θ.width)
    (ho : Probe.Ordinary θ o (normalizedKernel Q) Δ) (t : Letter.Pattern A) :
    Letter.Period.Magnetic.Cylinder.observation S.protect hp S.region.small θ o X t
      (F.slice o θ.width) = Letter.frequency (T.sensor.draw (normalizedLaw Q)) t := by
  let R := Letter.Period.Magnetic.Cylinder.read S.protect S.region.small θ o (F.slice o θ.width)
  have hb : Emits θ R Δ (normalizedKernel Q) vacant := by
    intro w hw'
    dsimp only [R]
    rw [Letter.Period.Magnetic.Cylinder.read_point,F.put_slice,vacant_integral,mul_one]
    exact ho _ ⟨w.property.1,w.property.2.1⟩ hw'
  have hz := normalized S θ S.protect S.region.small R o S.region.small hi
    (cylinder_respects S.protect S.region.small θ o hi) hc hk ρ ht ha hX hw
    (cylinder_tested S.protect S.region.small θ o)
    s.normalized s.positive hr hcov s.regular (Mobius.Table.symmetric s.geometry.conformal)
    s.moments vacant_compact hb hT
  rw [he] at hz
  exact pattern s.normalized S.protect hp S.region.small θ o T hz t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
