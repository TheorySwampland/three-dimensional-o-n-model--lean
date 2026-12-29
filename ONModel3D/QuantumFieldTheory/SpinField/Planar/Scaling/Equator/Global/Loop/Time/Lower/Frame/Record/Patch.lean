module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Record.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Physical

/-! A magnetic patch in an open region gives a restriction in every algebra
containing the local magnetic multipliers of that region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open UniqueCFT.Entropy
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Recover (pullback)
open Planar.Recovery.Plane (Realization space vacuum)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "H" => Hilbert hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

include hS ha hl hn he

/-- A patch event is realized by a self-adjoint local magnetic multiplier. -/
theorem patch_cut {O C : Set ℂ} (hO : IsOpen O) (hC : IsOpen C) (hOC : Disjoint O C)
    {B : VonNeumannAlgebra H}
    (hB : ∀ D : Set ℂ, IsOpen D → Bornology.IsBounded D → D ⊆ O → ∀ X ∈ D₀, X ∈ N D → X ∈ B)
    {x y : ℂ} (hre : x.re ≤ y.re) (him : x.im ≤ y.im) (hxy : Planar.Recovery.Plane.Local.rectangle x y ⊆ O)
    {E : Set (Field 2)}
    (hE : MeasurableSet[Planar.Recovery.Plane.Footprint.patchGerm μ (Planar.Recovery.Plane.Local.rectangle x y)] E) :
    E ∈ cuts (N C) B J := by
  obtain ⟨⟨E₀,hg,hEE⟩,hm⟩ := hE
  obtain ⟨D,hDo,hDc,hxD,hDO⟩ := Planar.Recovery.Plane.Footprint.exists_open_inside
    (Planar.Recovery.Plane.Contact.compact_rectangle x y) hO hxy
  obtain ⟨D',hDo',hDc',hDD,hDO'⟩ := Planar.Recovery.Plane.Footprint.exists_open_inside hDc hO hDO
  have hD : Sweep.Window D := ⟨hDo.measurableSet,hDc.isBounded.subset subset_closure⟩
  have hz := Planar.Recovery.Plane.Footprint.germ_le_zeroRecord (Planar.Recovery.Plane.Local.rectangle x y) E₀ hg
  let f : Field 2 → ℝ := E₀.indicator fun _ => 1
  have hf : Measurable[Scaling.Selection.Letter.Packet.Field.Plane.zeroRecord] f :=
    measurable_const.indicator hz
  have hb (φ : Field 2) : |f φ| ≤ 1 := by
    by_cases h : φ ∈ E₀ <;> simp [f,h]
  have hfr : Measurable[rectangleRecord μ D] f :=
    measurable_const.indicator (patch_le_rectangleRecord hre him hxD _
      (Planar.Recovery.Plane.Footprint.le_completed
        ((Planar.Recovery.Plane.Footprint.germ_le_zeroRecord _).trans
          Scaling.Selection.Letter.Packet.Field.Plane.zeroRecord_le) _ hg))
  have hi := Planar.Recovery.Plane.Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ h => Light.Slab.Band.estimate.strip hν hW (ht.mono_left h))
  obtain ⟨b,hfit,hs⟩ := Scaling.Recovery.Plane.Arm.Exhaust.rectangle_reading r hi he hD hDo hfr hb
  obtain ⟨hmem,hact⟩ := Planar.Recovery.Plane.Arm.Diagonal.lift r hν hS ha hl hn hu hW ht he hD hfit hf hb hs
  have hj := j_vacuum r hν hS ha hl hn hu v₀ ht he
  have hvec := Planar.Recovery.Plane.Arm.action_along r hν hS ha hl hn hu v₀ ht he b f hf hb
    (hs.limit.mono_left hu) (vacuum μ)
  rw [hj] at hvec
  have hloc := (Planar.Recovery.Plane.Arm.Diagonal.restrict hν hS ha hl hn hu hW ht he hD hDo'
    (hDc'.isBounded.subset subset_closure) hDD hfit hvec).mem
  refine ⟨hm,_,hB D' hDo' (hDc'.isBounded.subset subset_closure) (subset_closure.trans hDO') _ hmem hloc,
    ?_,?_,?_⟩
  · exact (Light.Symmetry.ambient hν hS ha hl hn hu hW ht he).localize hC
      (hOC.mono_left (subset_closure.trans hDO')) hloc
  · change star (pullback P (Magnetic.op V b)) = _
    rw [← Light.Recover.pullback_star,(Magnetic.op_self V b).star_eq]
  · intro v
    refine ⟨Planar.Recovery.Plane.Sheet.multiplier μ f hf hb v,hact v,?_⟩
    rw [Planar.Recovery.Plane.Sheet.multiplier_apply]
    filter_upwards [Planar.Recovery.Plane.Sheet.mul_ae μ.toMeasure f _ hb v.val,hEE.mem_iff] with φ h₁ h₂
    rw [h₁]
    by_cases h : φ ∈ E₀
    · simp [f,h,h₂.mpr h]
    · simp [f,h,mt h₂.mp h]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
