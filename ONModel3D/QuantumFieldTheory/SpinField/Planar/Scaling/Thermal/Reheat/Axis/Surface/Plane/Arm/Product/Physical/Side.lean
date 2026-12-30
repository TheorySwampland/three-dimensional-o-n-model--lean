module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Side
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Balance

/-! A one-sided thermal event acts by a magnetic reading avoiding the other hole
and marks the corresponding event in the field law. -/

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
open Light.Recover (pullback)
open Collar (Joint)
open Planar.Recovery.Plane.Arm.Collar (Reads Word omitted mark measurable_mark mark_le pairFun measurable_slot)
open Planar.Recovery.Plane.Arm.Product (Code Coordinates cut_ae)
open Lower.Frame (Marks)

export Planar.Recovery.Plane.Arm.Product.Physical (others_pair)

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

omit [IsProbabilityMeasure ρ] in
include r hS hβ hu in
/-- An event of one slot acts on functions of the codes as one reading. -/
theorem side_reading {F : Ultrafilter Index} {X Y : Set ℂ} {hd : Disjoint X Y} (I : Joint β ρ π G a U μ F hd)
    (i : Fin 2) (hr : Opening.Regular ρ β μ π G a (omitted X Y i)) (s : Set (Code × Code)) (hs : MeasurableSet s) :
    ∃ (b : ℕ → Reading) (f : Field 2 → ℝ), Reads ρ π G a U (omitted X Y i) b f ∧
      f =ᵐ[μ.toMeasure] (fun φ => mark s (I.codes.slot i φ)) ∧
      ∀ x, I.ι (I.q.side i s hs x) = Magnetic.op F b (I.ι x) := by
  obtain ⟨b, f, hb, hf⟩ := Collar.exists_reads r hS hβ hu hr
    ((measurable_mark hs).comp (I.codes.measurable_slot i)) (fun _ => mark_le s _)
  refine ⟨b, f, hb, hf, fun x => ?_⟩
  have key (w : Word ρ π G a U I.codes) (hw : ∀ z, pairFun w.F w.H z =
      ((fun z : Code × (Fin 2 → Code) => (z.1, z.2 i)) ⁻¹' s).indicator (fun _ => 1) z)
      (hop : ∀ v, Magnetic.op F w.b (Magnetic.op F w.c v) = Magnetic.op F b v) :
      I.ι (I.q.side i s hs x) = Magnetic.op F b (I.ι x) := by
    rw [← hop, ← I.ι_multiply]
    apply congrArg I.ι
    apply Lp.ext
    filter_upwards [cut_ae I.q.law _ (measurable_slot i hs) x, I.multiply_ae w x] with z h₁ h₂
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [hw]
    by_cases h : z ∈ (fun z : Code × (Fin 2 → Code) => (z.1, z.2 i)) ⁻¹' s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  have hval (z : Code × (Fin 2 → Code)) : ((mark s (z.1, z.2 i) : ℝ) : ℂ) =
      ((fun z : Code × (Fin 2 → Code) => (z.1, z.2 i)) ⁻¹' s).indicator (fun _ => 1) z := by
    let T := (fun z : Code × (Fin 2 → Code) => (z.1, z.2 i)) ⁻¹' s
    by_cases h : (z.1, z.2 i) ∈ s
    · have h' : z ∈ T := h
      rw [mark, Set.indicator_of_mem h, Set.indicator_of_mem h', Complex.ofReal_one]
    · have h' : z ∉ T := h
      rw [mark, Set.indicator_of_notMem h, Set.indicator_of_notMem h', Complex.ofReal_zero]
  fin_cases i
  · refine key ⟨b, fun _ => one, mark s, fun _ => 1, measurable_mark hs, measurable_const, mark_le s,
      fun _ => (abs_one).le, f, fun _ => 1, hb, one_reads X, hf, .rfl⟩ (fun z => ?_) fun v => ?_
    · rw [pairFun, mul_one]
      exact hval z
    · rw [op_one]
      rfl
  · refine key ⟨fun _ => one, b, fun _ => 1, mark s, measurable_const, measurable_mark hs, fun _ => (abs_one).le,
      mark_le s, fun _ => 1, f, one_reads Y, hb, .rfl, hf⟩ (fun z => ?_) fun v => ?_
    · rw [pairFun, one_mul]
      exact hval z
    · rw [op_one]
      rfl

set_option maxHeartbeats 900000 in
include r hS hβ he l hg hi in
/-- The physical form of the preceding reading. -/
theorem side_physical {X Y : Set ℂ} {hd : Disjoint X Y} (I : Joint β ρ π G a U μ V hd)
    (e : Coordinates I.q Ω J) (hι : ∀ f, P (e.U f) = I.ι f) (i : Fin 2)
    (ho : IsOpen (omitted X Y i)) (hne : (omitted X Y i).Nonempty) (hb : Bornology.IsBounded (omitted X Y i))
    (hr : Opening.Regular ρ β μ π G a (omitted X Y i)) (s : Set (Code × Code)) (hs : MeasurableSet s) :
    e.U.conjStarAlgEquiv (I.q.side i s hs) ∈ D₀ ∧
      e.U.conjStarAlgEquiv (I.q.side i s hs) ∈ (N (omitted X Y i)).commutant ∧
      Marks J {φ | (I.codes.c φ, I.codes.x i φ) ∈ s} (e.U.conjStarAlgEquiv (I.q.side i s hs) Ω) := by
  obtain ⟨b, f, hbr, hf, hact⟩ := side_reading r hS hβ hu I i hr s hs
  have hconj : e.U.conjStarAlgEquiv (I.q.side i s hs) = pullback P (Magnetic.op V b) := by
    refine ContinuousLinearMap.ext fun y => (pullback_vector ?_).symm
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hι, hact, ← hι, LinearIsometryEquiv.apply_symm_apply]
  have hred := Diagonal.exterior (J := J) r hS hβ hu hW ht he l hg hi ho hne hbr.1 hbr.2.1 hbr.2.2.1 hbr.2.2.2
  rw [hconj]
  refine ⟨hred.mem, Diagonal.remote hu hW ht he l ho hb hbr.1, ?_⟩
  obtain ⟨y, hy⟩ := Reset.limit_vector (μ := μ) hbr
  refine ⟨y, ?_, (pullback_vector ?_).symm⟩
  · filter_upwards [hy, hf] with φ h₁ h₂
    rw [h₁, h₂]
    let T := {φ | (I.codes.c φ, I.codes.x i φ) ∈ s}
    by_cases h : I.codes.slot i φ ∈ s
    · have h' : φ ∈ T := h
      rw [mark, Set.indicator_of_mem h, Set.indicator_of_mem h', Complex.ofReal_one]
    · have h' : φ ∉ T := h
      rw [mark, Set.indicator_of_notMem h, Set.indicator_of_notMem h', Complex.ofReal_zero]
  · exact l.represented_along b y hy hbr.2.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical
end
