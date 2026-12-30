module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cone.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Atom.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cone.Layer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Board
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Side
import Mathlib.Tactic.FinCases

/-! Read the physical order directly on the two recorded slots.
Strictly positive chart functions separate the entire positive cone. -/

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

open Thermal.Dose.Transport.Physical (upper upper_closed upper_zero upper_add upper_smul upper_pair
  upper_of_low one one_ae cone_match)
open Planar.Recovery.Plane.Arm.Collar (Joint positive mark)
open Planar.Recovery.Plane.Arm.Product (Code cut cut_ae)
open scoped InnerProductSpace

private theorem slots :
    (inferInstance : MeasurableSpace (Code × (Fin 2 → Code))) ≤
      .comap (fun z => (z.1,z.2 0)) inferInstance ⊔
      .comap (fun z => (z.1,z.2 1)) inferInstance := by
  refine (Product.side_generate (C := Code) (X := Code) (ι := Fin 2)).le.trans ?_
  refine iSup_le fun i => ?_
  fin_cases i
  · exact le_sup_left
  exact le_sup_right

omit [IsProbabilityMeasure ρ] in
include hS ha hl hn hu r in
theorem chart_order {hd : Disjoint X Y} (I : Joint ρ π G a U μ V hd)
    (hrX : Regular ρ ν μ π G a X) (hrY : Regular ρ ν μ π G a Y)
    (E : I.q.space ≃ₗᵢ[ℂ] Hilbert hν v₀ τ) (hE : ∀ f, P (E f) = I.ι f)
    (f : I.q.space) : E f ∈ Thermal.Dose.Transport.Physical.upper hν hW τ ↔ f ∈ positive I.q.law := by
  refine cone_match (upper_closed hν hW τ) (upper_zero hν hW τ)
    (fun _ hx _ hy => upper_add hν hW τ hx hy) (fun _ hc _ hx => upper_smul hν hW τ hc hx)
    (fun _ hx _ hy => upper_pair hν hW τ hu hx hy) E slots
    (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd)) ?_ f
  intro A hA B hB
  refine Thermal.Dose.Transport.Physical.rectangle_upper r hν hS ha hl hn hu hW ht I hrX hrY hA hB
    fun w hF hH => ?_
  refine (hE _).trans (congrArg I.ι ?_)
  apply Lp.ext
  have hm (j : Fin 2) : Measurable (fun z : Code × (Fin 2 → Code) => (z.1,z.2 j)) :=
    measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  let x := cut I.q.law _ (hm 1 hB) (one I.q.law)
  filter_upwards [cut_ae I.q.law _ (hm 0 hA) x,cut_ae I.q.law _ (hm 1 hB) (one I.q.law),
    one_ae (μ := I.q.law),
    (Collar.pairFun_memLp _ w.measurable_F w.measurable_H w.F_le w.H_le).coeFn_toLp] with z hz hx ho hv
  refine hz.trans (Eq.trans ?_ hv.symm)
  change x z = _ at hx
  rw [Collar.pairFun,hF,hH]
  unfold mark
  by_cases h : (z.1,z.2 0) ∈ A <;> by_cases k : (z.1,z.2 1) ∈ B <;>
    simp [Set.indicator,h,k,hx,ho]

theorem strict_chart {D : Type*} [MeasurableSpace D] {m : Measure D} {x y : Lp ℂ 2 m}
    (hx : ∀ᵐ z ∂m, 0 < (x z).re ∧ (x z).im = 0) (hy : y ∈ positive m)
    (hz : (⟪x,y⟫_ℂ).re = 0) : y = 0 := by
  have hp : x ∈ positive m := hx.mono fun _ h => ⟨h.1.le,h.2⟩
  have hg := Thermal.Dose.Transport.Physical.cut_of_orthogonal hp hy hz
  refine Eq.trans ?_ hg
  apply Lp.ext
  filter_upwards [hx, cut_ae m _ (Thermal.Dose.Transport.Physical.support_measurable x) y]
    with z h h'
  rw [h',Set.indicator_of_mem (show z ∈ Thermal.Dose.Transport.Physical.support x from h.1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reference
end
