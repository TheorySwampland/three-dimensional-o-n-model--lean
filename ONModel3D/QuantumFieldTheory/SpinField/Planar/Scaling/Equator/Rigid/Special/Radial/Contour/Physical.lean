module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.System

/-! The physical data give a terminal system at each admissible
dyadic separation with the same constant on all the grids. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Rigid.Special.Axis.Purity (frame frame_local)
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization)
open Thermal.Exclusion.Delete.Exterior (System)
open Thermal.Exclusion.Delete.Exterior.Shell
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S (probeUnit ν S p) (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (d : Mesh.Surface r hν hS ha hl hn hu hW ht he)

local notation "τ" => ht.mono_left hu

variable (I : Submodule ℂ (Hilbert hν (nested_le U hW) (ht.mono_left hu)))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) (ht.mono_left hu))))
    {N : ℕ → ℕ} (hN : Tendsto (fun i => (N i : ℝ) / Real.exp (t i)) U (𝓝 1))
    {c A : ℝ} {k : ℕ}

local notation "C" => frame hν hW τ (realizes hν hu hW ht d.heated I hI)
local notation "S₀" => motion d.stage d.heated I hI

include hN

theorem contour_at (hu₀ : Contours.Uniform.{0,0,0} c A k) (hk : 4 ≤ k)
    (hs : Contours C S₀ N c k) : System C S₀ N k A := by
  have htop := scale_top τ one_pos (show Tendsto (fun i => Real.exp (-(t i)) * (N i : ℝ)) U (𝓝 1)
    from hN.congr fun i => by rw [Real.exp_neg,div_eq_inv_mul])
  refine hu₀ htop (regular d.stage d.heated I hI)
    (frame_positive hν hu hW ht d.heated I hI) (unit_step d.stage d.heated I hI)
    (physical_plates r hν hS ha hl hn hu hW ht he d.space d.speed d.dilates
      d.stage d.heated I hI hN) hs ?_
  intro b hb r' hr
  have h := scale_ratio hN hr
  exact frame_local hν hW τ _ hb (scale_top τ hb h) h hk

theorem physical_contour (hB : Current.BoundedTwist) (hc : 0 ≤ c)
    (hs : ∀ᶠ k in atTop, Contours C S₀ N c k) :
    ∃ A > (0:ℝ), ∀ᶠ k in atTop, System C S₀ N k A := by
  obtain ⟨A,hA,h⟩ := Contours.uniform.{0,0,0} hB hc
  refine ⟨A,hA,?_⟩
  filter_upwards [hs,eventually_ge_atTop 4,h] with k hk h₄ h₁ using
    contour_at r hν hS ha hl hn hu hW ht he d I hI hN h₁ h₄ hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
