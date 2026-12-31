module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Scale.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Generator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Assemble the three plate identities on a common annulus,
including the spatial factor of i from Wick rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Critical MeasureTheory Filter NonGaussian
open Axis.Purity.Insert (Grid Column)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le origin)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Thermal.Dose.Transport.Physical (inverse inversion scaling)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (X : Column g)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends
local notation "V" => inverse (inversion d.speed) Θ (scaling d.speed) 0
local notation "R" => travel (translation hν hW g.tends)


open Critical.Interaction
open Axis.Purity.Insert (germ)
open WallFilter.Plane (Annular opposite)

variable {g} (hc : Conformal (Equator.Magnetic.kernel g.Q) X.Δ)

local notation "G₀" => Planar.Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn
  g.large hW g.speed g.scale
local notation "L₀" => scaling d.speed
local notation "U₀" => time R

include hc


open Axis.Purity.Insert (germ_local germ_real germ_conserved)
open Equator.Loop.Time.Light.Plane (localNet)


open Thermal.Exclusion.Delete.Exterior.Shell (velocity)

set_option maxHeartbeats 1600000 in
theorem weight_time {r b q : ℝ} {A : H →L[ℂ] H}
    (hr : 0 < r) (_hb : 0 < b) (hq : 2*r ≤ q) (hA : Annular G₀ U₀ V L₀ r b A)
    {y : H} (hy : y ∈ orbit U₀) (s : ℝ) :
    (∫ z : ℂ, plateAt q z • weight (fun _ => QFTInfra.CFT.axis 2) s
      (jump (germ hW X) y A Ω) z) = ⟪y,energy U₀ (A Ω)⟫_ℂ := by
  simp only [weight_axis]
  exact time_plate hW c hn X hc d.kinematics d.disks d.rays d.space d.speed hr
    (by linarith only [hr,hq]) (hA.direct (Inversion.identity c hn hW d X hc).region) hy

set_option maxHeartbeats 1600000 in
theorem weight_special {r b q : ℝ} {A : H →L[ℂ] H}
    (hr : 0 < r) (hb : 0 < b) (hq : 2*r ≤ q) (hA : Annular G₀ U₀ V L₀ r b A)
    {y : H} (hy : y ∈ orbit U₀) (s : ℝ) :
    (∫ z : ℂ, plateAt q z • weight (Thermal.Exclusion.Delete.Exterior.Shell.velocity 1) s (jump (germ hW X) y A Ω) z) =
      ⟪y,-WallFilter.Plane.translated U₀ V L₀ s (A Ω)⟫_ℂ := by
  have h := (Inversion.identity c hn hW d X hc).region
  have hΩ : Ω ∈ orbit U₀ := fixed_orbit h.fixed
  have hj (k) : Continuous (jump (germ hW X) y A Ω k) :=
    (continuous_current (germ hW X) (travel_shift _) (plane_commute hν hW g.tends)
      (plane_clock hν hW g.tends) (plane_symm hν hW g.tends) hy hΩ (hA.direct h) k).comp
      (continuous_const.prodMk continuous_id)
  have ht := weight_time c hn hW d X hc hr hb hq hA hy s
  simp only [weight_axis] at ht
  rw [combine (by linarith only [hr,hq] : 0 < q) hj s,ht,
    Inversion.special_plate c hn hW d X hc hr hb hq hA hy,
    scale_plate c hn hW d X hc hr hb hq hA hy]
  simp only [WallFilter.Plane.translated,inner_neg_right,inner_sub_right,
    inner_add_right,← Complex.coe_smul,inner_smul_right,smul_eq_mul]
  push_cast
  linear_combination (2*(s:ℂ)*⟪y,deriv (fun t => L₀ t (A Ω)) 0⟫_ℂ) * Complex.I_sq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
