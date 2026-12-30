module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Source
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Vacuum

/-! The conditional code and physical space meet the three comparison
conditions in the thermal ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane
open Hole (Reading)
open scoped Topology
open Light (Index)
open Light.Plane (nested nested_le)
open Light.Recover (pullback pullback_inner)
open Collar (Joint pairVector mem_reads)
open Planar.Recovery.Plane.Arm.Collar (Word)
open Planar.Recovery.Plane.Arm.Product (Code Bridge)
open Planar.Recovery.Plane.Arm.Product.Bridge (shadow_inner)
open Planar.Recovery.Plane.Arm.Product.Physical (projection_commute)
open scoped InnerProductSpace

export Planar.Recovery.Plane.Arm.Product.Physical (exteriors)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2} {β : ℕ → Length.Band}
    {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Surface.Realization ρ β μ π G (fun i => Planar.Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {J : space μ →ₗᵢ[ℂ] Hilbert β (nested_le U hW) (ht.mono_left hu)}
    (l : Link ρ β μ π G (nested_le U hW) (ht.mono_left hu) J)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => realize β v₀ τ
local notation "Ω" => origin β v₀ τ
local notation "N" => localNet β v₀ τ
local notation "D₀" => Planar.Recovery.Plane.Arm.Diagonal.net P N J
variable (hg : Generation t (realize β (nested_le U hW) (ht.mono_left hu))) (hi : Opening.Expands r)
    (hcorner : Guard.Corner) (hscr : Opening.Buffer.Screens)

local notation "K" => Light.Ultra.Space V Light.Wave.Layer

/-- The physical space and the functions of the codes in the ultraproduct. -/
def bridge {X Y : Set ℂ} {hd : Disjoint X Y} (I : Joint β ρ π G a U μ V hd) :
    Bridge I.q (Hilbert β v₀ τ) K := ⟨P, I.ι⟩

set_option maxHeartbeats 900000 in
include r hS hβ he l hg hi in
theorem side_commute {X Y : Set ℂ} {hd : Disjoint X Y} (I : Joint β ρ π G a U μ V hd)
    (hoX : IsOpen X) (hneX : X.Nonempty) (hoY : IsOpen Y) (hneY : Y.Nonempty)
    (hrX : Opening.Regular ρ β μ π G a X) (hrY : Opening.Regular ρ β μ π G a Y) (i : Fin 2) (s : Set (Code × Code))
    (hs : MeasurableSet s) : Commute (bridge hu hW ht I).shadow (I.q.side i s hs) := by
  let A := (P).toContinuousLinearMap.comp (P).toContinuousLinearMap.adjoint
  have hA (w : Word ρ π G a U I.codes) : Commute A (Magnetic.op V w.b) ∧ Commute A (Magnetic.op V w.c) :=
    ⟨projection_commute (Diagonal.exterior (J := J) r hS hβ hu hW ht he l hg hi hoY hneY w.reads_b.1 w.reads_b.2.1
        w.reads_b.2.2.1 w.reads_b.2.2.2),
      projection_commute (Diagonal.exterior (J := J) r hS hβ hu hW ht he l hg hi hoX hneX w.reads_c.1 w.reads_c.2.1
        w.reads_c.2.2.1 w.reads_c.2.2.2)⟩
  have h := I.compress_cut (Collar.exists_word r hS hβ hu hrX hrY I.codes) hA _
    ((measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) hs)
  have he : (bridge hu hW ht I).shadow = I.compress A := by
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    rw [shadow_inner, I.compress_inner]
    change ⟪(P).toContinuousLinearMap.adjoint (I.ι y), (P).toContinuousLinearMap.adjoint (I.ι x)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [he]
  exact h

set_option maxHeartbeats 900000 in
include r hS hβ he l hg hi hcorner hscr in
theorem source {X Y : Set ℂ} {hd : Disjoint X Y} (I : Joint β ρ π G a U μ V hd)
    (hoX : IsOpen X) (hneX : X.Nonempty) (hbX : Bornology.IsBounded X) (hoY : IsOpen Y)
    (hneY : Y.Nonempty) (hbY : Bornology.IsBounded Y) (hXY : Disjoint (closure X) (closure Y))
    (hrX : Opening.Regular ρ β μ π G a X) (hrY : Opening.Regular ρ β μ π G a Y)
    (hrXY : Opening.Regular ρ β μ π G a (X ∪ Y)) :
    (bridge hu hW ht I).Source (exteriors V a X Y) where
  side := side_commute r hS hβ hu hW ht he l hg hi I hoX hneX hoY hneY hrX hrY
  span := by
    rintro _ ⟨x, rfl⟩
    have hvac := Collar.vacuum_mem r hS hβ hu hW ht he hi hcorner hscr
      hoX hbX hXY hd (.inl (hbX.union hbY)) hrX hrXY
    have hx := Intersection.physical β hW τ he l.localized hd hoX hbX hoY hbY
      (l.ambient.cyclic X hoX hneX)
      (l.ambient.cyclic Y hoY hneY) hvac x
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_) hx
    rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, _, ⟨f, hf, ho, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨φ, hb'⟩ := mem_reads hb
    obtain ⟨ψ, hc'⟩ := mem_reads hc
    obtain ⟨w, rfl, rfl⟩ := exists_first r hu I.codes hrY hb' hrX hc'
    refine ⟨Law.op V f hf, ⟨f, hf, ho, rfl⟩, w.value _ (measurableSet_lt measurable_const I.measurable_k), ?_⟩
    change Law.op V f hf (I.ι _) = _
    rw [I.read, pairVector]
    have h₁ (b : ℕ → Reading) (x) : Law.op V f hf (Magnetic.op V b x) = Magnetic.op V b (Law.op V f hf x) :=
      congrArg (fun T => T x) (Law.op_read V f hf b).eq
    have h₂ (b c : ℕ → Reading) (x) : Magnetic.op V b (Magnetic.op V c x) = Magnetic.op V c (Magnetic.op V b x) :=
      congrArg (fun T => T x) (Planar.Recovery.Plane.Arm.Diagonal.op_commute V b c).eq
    rw [h₁, h₁, h₂]
  exterior := by
    rintro _ ⟨f, hf, ho, rfl⟩ x ⟨ζ, hζ⟩
    have hoX' : Law.Outside V a X f := ho.mono fun p hp x y hxy => hp x y
      (Planar.Recovery.Plane.Arm.Product.Reset.rest_mono p (fun k hk => by
        rw [Law.mem_bits] at hk ⊢
        exact ⟨hk.1, .inl hk.2⟩) hxy)
    obtain ⟨c, hc, hcomp, hred⟩ := Diagonal.compress (J := J) r hS hβ hu hW ht he l hg hi hoX hneX hbX hrX f hf hoX'
    obtain ⟨ψ, hc'⟩ := mem_reads hc
    obtain ⟨w, hwb, rfl⟩ := exists_first r hu I.codes hrY (one_reads Y) hrX hc'
    refine ⟨I.multiply w x, fun ξ => ?_⟩
    change ⟪Law.op V f hf (I.ι x), P ξ⟫_ℂ = ⟪I.ι (I.multiply w x), P ξ⟫_ℂ
    change P ζ = I.ι x at hζ
    rw [I.ι_multiply, hwb, op_one, one_apply_eq_self, ← hζ, ← inner_conj_symm, ← pullback_inner, hcomp,
      pullback_inner, inner_conj_symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical
end
