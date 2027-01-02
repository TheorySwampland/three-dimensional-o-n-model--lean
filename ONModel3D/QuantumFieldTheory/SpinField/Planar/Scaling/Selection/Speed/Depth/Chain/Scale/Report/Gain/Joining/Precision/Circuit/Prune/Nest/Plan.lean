module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the rate and all separation bounds before the number and disposition of the rings are specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong.Exterior (Cylinder)
open Equator.Rigid (normalizedLaw)
open Stress.Fixed
open Stress.Fixed.Gap.Compact (ProductControl productControl)
open Shield.Cascade
open Real (exp)
open scoped Classical Topology

variable {Q : FieldLaw 2} {Δ D : ℝ} {n : ℕ}
local notation "μ" => normalizedLaw Q
local notation "m₀" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

def dyadic (n : ℕ) : ℝ := 2^n

def rarity (n : ℕ) := exp (-(dyadic n)/2)

def saving (n : ℕ) (D : ℝ) := (dyadic n)^(-D)

theorem dyadic_one (n : ℕ) : 1 ≤ dyadic n := one_le_pow₀ one_le_two

theorem saving_pos (n : ℕ) (D : ℝ) : 0 < saving n D :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (dyadic_one n)) _

structure Plan (s : Radial.System Q Δ) (D : ℝ) (n : ℕ) where
  source : Source Q
  K : ℝ
  p : ℕ
  B : ℝ
  C : ℝ
  δ : ℝ
  wide : 1 < dyadic n
  positive : 0 < K
  pos : 0 < δ
  norm : 0 ≤ C
  separate : Divides (normalizedLaw Q)
  damping : Damping s p C
  gain : C*(Real.sqrt (rarity n) + ((2:ℝ)⁻¹ ^ p)^n) ≤ δ
  gap : B*((dyadic n)^(-(p:ℝ)) + 2*δ)*K ≤ saving n D
  product : ProductControl source.ν K
  transfer : source.Transfer K p B

variable {u : RealTest} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

theorem prepare (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hu : u ≠ 0) (hQ : Q ∈ clusterLaws ν S u)
    (hD : 0 < D) : ∀ᶠ n : ℕ in atTop, Nonempty (Plan s D n) := by
  obtain ⟨p,hp,_,hc⟩ := Gap.Compact.enclosed_choice hD
  obtain ⟨B,hB,hT⟩ := Shell.transfers hν Current.bounded_twist (Nat.cast_nonneg p)
  obtain ⟨C,hC,hd⟩ := damping s hp
  obtain ⟨a,z,ha,hl⟩ := (Plane.source s hν hS hu hQ).1
  let d : Source Q := ⟨ν,hν,S,hS,z,a,ha,hl⟩
  obtain ⟨K,hK,hcontrol,htransfer⟩ := d.match_cost Current.bounded_twist (Nat.cast_pos.mpr hp)
    hB.le hT
  have hs : Divides μ := fun r =>
    Annulus.separates hν hS hu hQ ⟨_,s.positive⟩ 0 r.property
  have hC' := zero_lt_one.trans_le hC
  filter_upwards [hc B K C hB.le hK.le hC'.le,eventually_gt_atTop 0] with n hn hn'
  have hη : 0 < rarity n := Real.exp_pos _
  exact ⟨⟨d,K,p,B,C,C*(Real.sqrt (rarity n) + ((2:ℝ)⁻¹ ^ p)^n),one_lt_pow₀ one_lt_two hn'.ne',hK,mul_pos hC' (by positivity),
    hC'.le,hs,hd,le_rfl,hn (rarity n) le_rfl,hcontrol,htransfer⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
