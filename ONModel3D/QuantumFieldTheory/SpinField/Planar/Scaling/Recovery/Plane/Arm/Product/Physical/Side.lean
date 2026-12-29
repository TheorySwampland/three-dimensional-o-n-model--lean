module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Pairing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Strict
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Balance

/-! In the physical coordinates of two holes, a one-sided event is a magnetic
reading that avoids the other hole, and marks its field event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le origin localNet Hilbert)
open Light.Recover (pullback)
open Hole (Reading)
open Collar (Reads Codes Word Joint omitted mark measurable_mark mark_le pairFun)
open Diagonal (net)
open Lower.Frame (Record Marks outside others union_pair others_zero others_one)
open Recovery.Plane.Embedding (j j_realize)
open scoped Topology

theorem others_pair (X Y : Set ℂ) (i : Fin 2) : others ![X, Y] i = omitted X Y i := by
  fin_cases i
  · exact others_zero X Y
  · exact others_one X Y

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

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

omit [IsProbabilityMeasure ρ] in
include r hν hS ha hl hn hu in
/-- An event of one slot acts on functions of the codes as one reading. -/
theorem side_reading {F : Ultrafilter Index} {X Y : Set ℂ} {hd : Disjoint X Y} (I : Joint ρ π G a U μ F hd)
    (i : Fin 2) (hr : Regular ρ ν μ π G a (omitted X Y i)) (s : Set (Code × Code)) (hs : MeasurableSet s) :
    ∃ (b : ℕ → Reading) (f : Field 2 → ℝ), Reads ρ π G a U (omitted X Y i) b f ∧
      f =ᵐ[μ.toMeasure] (fun φ => mark s (I.codes.slot i φ)) ∧
      ∀ x, I.ι (I.q.side i s hs x) = Magnetic.op F b (I.ι x) := by
  obtain ⟨b, f, hb, hf⟩ := Collar.exists_reads r hν hS ha hl hn hu hr
    ((measurable_mark hs).comp (I.codes.measurable_slot i)) (fun _ => mark_le s _)
  refine ⟨b, f, hb, hf, fun x => ?_⟩
  have key (w : Word ρ π G a U I.codes) (hw : ∀ z, pairFun w.F w.H z =
      ((fun z : Code × (Fin 2 → Code) => (z.1, z.2 i)) ⁻¹' s).indicator (fun _ => 1) z)
      (hop : ∀ v, Magnetic.op F w.b (Magnetic.op F w.c v) = Magnetic.op F b v) :
      I.ι (I.q.side i s hs x) = Magnetic.op F b (I.ι x) := by
    rw [← hop, ← I.ι_multiply]
    apply congrArg I.ι
    apply Lp.ext
    filter_upwards [cut_ae I.q.law _ (Collar.measurable_slot i hs) x, I.multiply_ae w x] with z h₁ h₂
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

include r hS ha hl hn he in
/-- The physical form of the preceding reading. -/
theorem side_physical {X Y : Set ℂ} {hd : Disjoint X Y} (I : Joint ρ π G a U μ V hd)
    (e : Coordinates I.q Ω J) (hι : ∀ f, P (e.U f) = I.ι f) (i : Fin 2)
    (ho : IsOpen (omitted X Y i)) (hne : (omitted X Y i).Nonempty) (hb : Bornology.IsBounded (omitted X Y i))
    (hr : Regular ρ ν μ π G a (omitted X Y i)) (s : Set (Code × Code)) (hs : MeasurableSet s) :
    e.U.conjStarAlgEquiv (I.q.side i s hs) ∈ D₀ ∧
      e.U.conjStarAlgEquiv (I.q.side i s hs) ∈ (N (omitted X Y i)).commutant ∧
      Marks J {φ | (I.codes.c φ, I.codes.x i φ) ∈ s} (e.U.conjStarAlgEquiv (I.q.side i s hs) Ω) := by
  obtain ⟨b, f, hbr, hf, hact⟩ := side_reading r hν hS ha hl hn hu I i hr s hs
  have hconj : e.U.conjStarAlgEquiv (I.q.side i s hs) = pullback P (Magnetic.op V b) := by
    refine ContinuousLinearMap.ext fun y => (pullback_vector ?_).symm
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hι, hact, ← hι, LinearIsometryEquiv.apply_symm_apply]
  have hred := Diagonal.exterior r hν hS ha hl hn hu hW ht he ho hne hbr.1 hbr.2.1 hbr.2.2.1 hbr.2.2.2
  rw [hconj]
  refine ⟨hred.mem, Diagonal.remote hν hW τ he ho hb hbr.1, ?_⟩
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
  · rw [Light.Plane.realize_origin, Magnetic.op, Reading.multiplier_state, j_realize]
    exact Action.represented_along r hν hS ha hl hn hu v₀ b y hy hbr.2.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical
end
