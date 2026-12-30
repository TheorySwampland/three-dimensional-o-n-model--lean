module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reference.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reference.Signs
import Mathlib.Tactic.Linarith

/-! The positive clipped reset in the bounded two-hole chart
separates the physical cone. The full reset has the same property
whenever its action on the vacuum is physical. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reference

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Loop.Time.Light.Plane (nested nested_le Hilbert realize origin localNet)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Product.Reset
open Planar.Recovery.Plane.Arm.Law (root bits reference Words)
open Planar.Recovery.Plane.Arm.Collar (pairVector Reads predicted)
open Planar.Recovery.Plane.Hole (Reading)
open scoped Classical Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y : Set ℂ}

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Equator.Loop.Time.Light.Plane.realize hν v₀ τ
local notation "Ω" => Equator.Loop.Time.Light.Plane.origin hν v₀ τ

open Thermal.Dose.Transport.Physical (upper upper_pair upper_of_low)
open Planar.Recovery.Plane.Arm.Product.Physical
  (Holes exists_realized exists_coordinates left_root)
open scoped InnerProductSpace

variable {Z R D E : Set ℂ}

include r hν hS ha hl hn hu hW ht he

theorem weighted_strict (h : Holes ρ ν μ π G a X Y Z R D E) :
    ∃ x : Hilbert hν v₀ τ,
      P x = weighted V a X Z Y h.first.hole_ring (P Ω) ∧ x ∈ Thermal.Dose.Transport.Physical.upper hν hW τ ∧
      ∀ y ∈ Thermal.Dose.Transport.Physical.upper hν hW τ, (⟪x,y⟫_ℂ).re = 0 → y = 0 := by
  obtain ⟨F⟩ := exists_realized r hν hS ha hl hn hu hW ht he h
  obtain ⟨e,hι⟩ := exists_coordinates r hν hS ha hl hn hu hW ht he h F
  let T := F.factors.slots F.I.q
  let w := T.symm (Product.Physical.root F.I)
  let x := T (F.first w)
  have hx : ∀ᵐ z ∂F.I.q.law, 0 < (x z).re ∧ (x z).im = 0 :=
    left_root F.I F.factors.measurable_first F.factors.measurable_second
      F.factors.mem_first F.factors.mem_second F.first_ae
  have hc := chart_order r hν hS ha hl hn hu hW ht F.I h.regular_first h.regular_second e.U hι
  refine ⟨e.U x,?_,(hc x).mpr (hx.mono fun _ hp => ⟨hp.1.le,hp.2⟩),?_⟩
  · have h₁ : P Ω = F.I.ι (T w) := by
      rw [show T w = Product.Physical.root F.I from T.apply_symm_apply _,Equator.Loop.Time.Light.Plane.realize_origin]
      exact F.I.vacuum.symm
    exact (hι x).trans ((F.first_embed w).symm.trans (congrArg _ h₁.symm))
  intro y hy hz
  obtain ⟨g,rfl⟩ := e.U.surjective y
  rw [e.U.inner_map_map] at hz
  rw [strict_chart hx ((hc g).mp hy) hz,map_zero]

theorem reset_strict (h : Holes ρ ν μ π G a X Y Z R D E)
    {x : Hilbert hν v₀ τ} (hx : P x = Ultra.operator V (reset a X Z h.first.hole_ring) (P Ω)) :
    x ∈ Thermal.Dose.Transport.Physical.upper hν hW τ ∧ ∀ y ∈ Thermal.Dose.Transport.Physical.upper hν hW τ, (⟪x,y⟫_ℂ).re = 0 → y = 0 := by
  obtain ⟨w,hw,hp,hs⟩ := weighted_strict r hν hS ha hl hn hu hW ht he h
  rw [Equator.Loop.Time.Light.Plane.realize_origin] at hx hw
  refine ⟨upper_of_low hν hW τ (low_reset a X Z h.first.hole_ring vacuum_low)
    (hx.trans (Ultra.operator_vector V _ _)),fun y hy hz => hs _ hy ?_⟩
  obtain ⟨η,hη,heq⟩ := slack V a X Z Y h.first.hole_ring
  have hm : x - w ∈ Thermal.Dose.Transport.Physical.upper hν hW τ := by
    refine upper_of_low hν hW τ hη ?_
    rw [map_sub,hx,hw,heq]
  have h₁ := (upper_pair hν hW τ hu hp hy).1
  have h₂ := (upper_pair hν hW τ hu hm hy).1
  rw [inner_sub_left,Complex.sub_re,hz] at h₂
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reference
end
