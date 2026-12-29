module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Around
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Cost
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Paired

/-! A common lattice law realizes the exact windows of two readers.
The same marked comparison therefore controls their joint field limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Transfer

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Meet.Restart (boxUnit)
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry
open QFTInfra.Foundation UniqueCFT.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {A J : Type} [Fintype A] [Fintype J]
    {p ψ : RealTest} {Δ freq δ t : ℝ} {c : Spacing}
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {g : J → RealTest} {m : ℕ}
    {P Q : Reader (A × Tag.Bits)} {ρ : Group3 →* Equiv.Perm A}

theorem contract (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (Meet.Restart.joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ)
    (hready : ∀ᶠ L in Meet.Restart.joint hν S p μ c,
      Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t L)
    (he : Restart.Mask.Contract hν S (μ.map fun ω => c.val • ω) Δ ψ f R e freq δ t g m)
    (hP : Windowed P) (hQ : Windowed Q)
    (hp' : ∀ z ω a, (P.law (Omit.transform z ω)).mass ((bits ρ z).symm a) = (P.law ω).mass a)
    (hq' : ∀ z ω a, (Q.law (Omit.transform z ω)).mass ((bits ρ z).symm a) = (Q.law ω).mass a)
    (hn : (∫ ω, |(P.law ω).mean (Tag.mark 0) - e.val *
      Real.sin (freq * ω (componentTest 0 ψ))| ∂(μ.map fun ω => c.val • ω).toMeasure) < δ)
    (hn' : (∫ ω, |(Q.law ω).mean (Tag.mark 0) - e.val *
      Real.sin (freq * ω (componentTest 0 ψ))| ∂(μ.map fun ω => c.val • ω).toMeasure) < δ) :
    let W := (μ.map fun ω => c.val • ω).toMeasure
    let K := Omit.channel ψ f R e freq g m ((width m:ℝ)^Δ) t
    (∫ ω, (∑ a, |((Sensor.step Δ K P).law ω).mass a -
      ((Sensor.step Δ K Q).law ω).mass a|)^2 ∂W) ≤
      (∫ ω, (∑ a, |(P.law ω).mass a - (Q.law ω).mass a|)^2 ∂W)/4 := by
  intro W K
  refine limit hν hS hp hμ hΔ hc (K := K) Omit.interior hP hQ fun η hη => ?_
  let l := Meet.Restart.joint hν S p μ c
  have ht : Tendsto id l atTop := tendsto_id.mono_left (inf_le_left.trans inf_le_left)
  have hd : Sphere.Wall.Dilation ν id l Δ := fun i =>
    (visits hν hS hp hμ hΔ hc i 0).2.abs.eventually_le_const (by norm_num : |(1:ℝ)| < 2)
  have hl : HasFieldLimit l (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh k))
      (μ.map fun ω => c.val • ω) := (visits hν hS hp hμ hΔ hc m 0).1
  choose X hX using hP.visit hν hS l
  choose Y hY using hQ.visit hν hS l
  have hh := he (P := fun L => Meet.Restart.sensor hP.tight hS (boxUnit hν) L)
    (Q := fun L => Meet.Restart.sensor hQ.tight hS (boxUnit hν) L) ht hd hl hX (aligned hν hS hP hp') hY (aligned hν hS hQ hq')
    (near hν hS hl hψ hP hn) (near hν hS hl hψ hQ hn') hready
    (fun L => (hP.repeated hS hν L).square (hQ.repeated hS hν L)
      (Threshold.state_of_free hν).stationary) η hη
  filter_upwards [hh] with L hL
  simp only [Omit.rule]
  exact hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Transfer
