module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import Mathlib.Tactic.Ring

/-! The physical hemisphere entropy and the scaled cap readings on
the same realization supply the reference terms of the two sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real
open Loop.Time
open Light.Plane (origin_norm nested_le)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j)
open Selection.Speed (spacing)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open scoped Topology

local notation "Ξ" => Planar.Recovery.Block.Coupling.Space

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

def Both (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (Q : FieldLaw 2) : Prop :=
  ∀ (hQ : Q ∈ clusterLaws ν S p) (Δ : ℝ) (hd : Scales Q Δ), Conformal (Magnetic.kernel Q) Δ →
    ∀ (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
      (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q))
      (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
      (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
      (W : Ultrafilter (ℕ × ℕ)) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
      (ρ : Measure Ξ) (_ : IsProbabilityMeasure ρ) (x : ℕ → Ξ → SpinConfiguration 2) (X : Ξ → Field 2)
      (r : Realization ρ ν.toMeasure Q x X
        fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) ((spacing ∘ t) n)),
      let ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
      let he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
      let G := Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
      Kinematics G → DiskLaw G → Rays G →
        Averages (Sphere.calibrate hν hS hp hQ hd).2.1 G
          (j r hν hS ha hl hn hu (nested_le U hW) ht he) (Sphere.freeEnergy hν hS hp hQ hd)

theorem near_of_both (hb : Both hν hS hp Q) : OnSource hν hS hp Q Level.Near := by
  intro hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  have h := Sphere.calibrate hν hS hp hQ hd
  have hδ := prepare_dimension hν hS hp hQ hd
  have hC := Corner.circles hν hS hp hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht he K
  refine of_averages h.2.2 hδ (q.planar.matrix _ Metric.isOpen_ball Metric.isBounded_ball)
    (origin_norm hν (nested_le U hW) (ht.mono_left hu))
    (priced hν hS r ha hl hn hu hW ht he hp hQ hd hc K hD hY hC)
    (Condition.Close.physical r hν hS ha hl hn hu hW ht he hp hQ hd hc)
    (continuous hν hS hp hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY)
    (MirrorCap.mirror hν hS hp hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY)
    ?_ (fun _ hT _ hr => disk_cost r hν hS ha hl hn hu hW ht he hp hQ hd hc K hD hY hT hr)
    (hb hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY)
  intro T hT
  have hv := Polar.relative_disk hν hS hp hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY T
  rw [← excess_half (Δ := Δ) (G := G) (ξ := Sphere.vector r hν hS hp ha hl hd hu
    (nested_le U hW) ht he) hv.2]
  rw [excess,charge,cost,spherical hν hS ha hl hn h.2.1 hδ h.2.2 h.1 hT,
    show 2 * tan (π/2/2) = 2 by rw [show π/2/2 = π/4 by ring,tan_pi_div_four,mul_one]]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
