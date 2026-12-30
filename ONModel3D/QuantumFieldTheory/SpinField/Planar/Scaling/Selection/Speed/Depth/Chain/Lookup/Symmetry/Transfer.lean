module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Paired

/-! The field comparison uses precisely the resampled update of the
common lattice experiment, with its full contraction factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Transfer

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Meet.Restart (boxUnit)
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry
open QFTInfra.Foundation UniqueCFT.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field.Transfer (Windowed)
open Selection.Letter.Packet.Sensor (step)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {A J : Type} [Fintype A] [Fintype J]
    {p ψ : RealTest} {Δ freq δ t θ : ℝ} {c : Spacing}
    {q r : ℕ} {f : Piece.Row q r → RealTest} {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {e : Tag.Gain} {g : J → RealTest} {m : ℕ}
    {P Q : Reader (A × Tag.Bits)} {ρ : Group3 →* Equiv.Perm A}

theorem contract (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (Meet.Restart.joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ)
    (hready : ∀ᶠ L in Meet.Restart.joint hν S p μ c,
      Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t L)
    (he : Lookup.Wall.Contract hν S (μ.map fun ω => c.val • ω) Δ ψ f e freq δ t g m θ D)
    (hP : Windowed P) (hQ : Windowed Q)
    (hp' : ∀ z ω a, (P.law (Omit.transform z ω)).mass ((bits ρ z).symm a) = (P.law ω).mass a)
    (hq' : ∀ z ω a, (Q.law (Omit.transform z ω)).mass ((bits ρ z).symm a) = (Q.law ω).mass a)
    (hn : (∫ ω, |(P.law ω).mean (Tag.mark 0) - e.val *
      Real.sin (freq * ω (componentTest 0 ψ))| ∂(μ.map fun ω => c.val • ω).toMeasure) < δ)
    (hn' : (∫ ω, |(Q.law ω).mean (Tag.mark 0) - e.val *
      Real.sin (freq * ω (componentTest 0 ψ))| ∂(μ.map fun ω => c.val • ω).toMeasure) < δ) :
    let W := (μ.map fun ω => c.val • ω).toMeasure
    let K := Lookup.channel ψ f g m ((width m:ℝ)^Δ) D
    (∫ ω, (∑ a, |((step Δ K P).law ω).mass a -
      ((step Δ K Q).law ω).mass a|)^2 ∂W) ≤
      (∫ ω, (∑ a, |(P.law ω).mass a - (Q.law ω).mass a|)^2 ∂W) * θ := by
  intro W K
  refine limit hν hS hp hμ hΔ hc (K := K) (θ := θ)
    (Lookup.interior ψ f g m ((width m:ℝ)^Δ) D) hP hQ fun η hη => ?_
  let l := Meet.Restart.joint hν S p μ c
  have ht : Tendsto id l atTop := tendsto_id.mono_left (inf_le_left.trans inf_le_left)
  have hd : Sphere.Wall.Dilation ν id l Δ := fun i =>
    (visits hν hS hp hμ hΔ hc i 0).2.abs.eventually_le_const (by norm_num : |(1:ℝ)| < 2)
  have hl : HasFieldLimit l (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh k))
      (μ.map fun ω => c.val • ω) := (visits hν hS hp hμ hΔ hc m 0).1
  choose X hX using hP.visit hν hS l
  choose Y hY using hQ.visit hν hS l
  have hh := he (P := fun L => Meet.Restart.sensor hP.tight hS (boxUnit hν) L)
    (Q := fun L => Meet.Restart.sensor hQ.tight hS (boxUnit hν) L) ht hd hl hX (Letter.Packet.Field.Transfer.aligned hν hS hP hp')
    hY (Letter.Packet.Field.Transfer.aligned hν hS hQ hq')
    (Letter.Packet.Field.Transfer.near hν hS hl hψ hP hn)
    (Letter.Packet.Field.Transfer.near hν hS hl hψ hQ hn') hready
    (fun L => (hP.repeated hS hν L).square (hQ.repeated hS hν L)
      (Threshold.state_of_free hν).stationary) η hη
  filter_upwards [hh] with L hL
  simp only [Lookup.rule]
  exact hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Transfer
