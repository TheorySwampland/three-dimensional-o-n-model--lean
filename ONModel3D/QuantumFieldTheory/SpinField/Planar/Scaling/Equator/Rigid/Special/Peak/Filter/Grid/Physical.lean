module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Removal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Gain.Exclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Table.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Table.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Physical
import Mathlib.Tactic.NormNum

/-! Transfer a small disk through the unmarked real fiber. The resulting
scalar preparations and the exterior contour on one physical grid
give both limiting mirror laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Grid

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le Hilbert localNet origin)
open Axis.Purity (frame)
open Axis.Dilation (Reality.plane)
open Planar.Recovery.Plane (Realization)
open Equator.Peak.Wall (Width.physical_evolution)
open Equator.Quiet.Level.Corner (Circles)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Delete.Exterior.Shell (Contours)
open Thermal.Exclusion.Delete.Exterior (System)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X
      (fun i => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S (probeUnit ν S p) (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (d : Mesh.Surface r hν hS ha hl hn hu hW ht he)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "M" => localNet hν v₀ τ
local notation "G" => Planar.Recovery.Plane.Physical.ground (z := probeUnit ν S p) hν hS ha hl hn hu hW ht he
local notation "Θ" => Reality.plane hν v₀ τ

variable (I : Submodule ℂ (Hilbert hν (nested_le U hW) (ht.mono_left hu)))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) (ht.mono_left hu))))
    {R : ℕ → ℝ}

local notation "N" => fun i => ⌊R i⌋₊
local notation "C" => frame hν hW τ (realizes hν hu hW ht d.heated I hI)
local notation "S₀" => motion d.stage d.heated I hI
local notation "V" => value d.heated I hI

open Thermal.Exclusion.Detection.Physical.Calibration (Coordinates Supply)
open Thermal.Dose.Transport.Physical renaming upper → physicalCone

theorem provides (hN : Tendsto N U atTop) (hp : Supply hν hW τ N) {b : ℝ} (hb : 0 < b) :
    Table.Provides C N b V M Ω (physicalCone hν hW τ) := by
  let h := Table.unmarked d.heated
  let hF := realizes hν hu hW ht h I hI
  let F := frame hν hW τ hF
  have hcoords : Coordinates hν hW τ F (value h I hI) := ⟨value_real h I hI,fun _ _ => rfl⟩
  have hΩ : Ω ≠ 0 := norm_ne_zero_iff.mp (by rw [Light.Plane.origin_norm]; exact one_ne_zero)
  obtain ⟨o,ho⟩ := value_onto h I hI (h.real _ d.stage.vacuum)
  have haux : Table.Provides F N b (value h I hI) M Ω (physicalCone hν hW τ) := by
    refine Table.provides h I hI hN hb hΩ ho (hcoords.vacuum ho) ?_
    intro χ
    exact hp _ χ F _ o (fiber_order h I hI χ) (frame_positive hν hu hW ht h I hI)
      hcoords hF ho (fun x hx => (value_positive h I hI x).mp hx) b hb
  refine haux.transfer fun z => ?_
  obtain ⟨w,hw⟩ := value_onto d.heated I hI (value_real h I hI z)
  refine ⟨w,hw,fun n => ?_⟩
  unfold F
  rw [Axis.Purity.frame_lift,Axis.Purity.frame_lift,hw]

theorem laws (hB : Current.BoundedTwist) (hs : Tendsto R U atTop)
    (hN : Tendsto (fun i => (⌊R i⌋₊:ℝ)/Real.exp (t i)) U (𝓝 1)) (hc : Circles G)
    (hp : Supply hν hW τ N)
    {k : ℕ} {A : ℝ} (hsys : System C S₀ N k A) :
    ∃ b e q B, MirrorLaws ν U R b e q B := by
  have htop : Tendsto N U atTop := tendsto_nat_floor_atTop.comp hs
  have hE := Equator.Peak.Wall.Width.physical_evolution r hν hS ha hl hn hu hW ht he
    d.space d.speed d.stage d.heated I hI hN
  have hL := labels (j := Ray.embedding d.heated I hI) hE hsys hB htop
  have hlev := levels_of_heated d.heated
  obtain ⟨L,hact⟩ := Action.physical d.space d.speed hc hlev
  have hslide := Shift.physical hν hW τ (realizes hν hu hW ht d.heated I hI) hN
  have hreal := Law.reflects d.stage d.heated
  have hprov := provides r hν hS ha hl hn hu hW ht he d I hI htop hp (by norm_num : (0:ℝ) < 1/128)
  have hg := Table.generates d.stage d.geometric (d.reading r hν hS ha hl hn hu hW ht he)
    hprov (by norm_num) d.heated I hI (d.generates r hν hS ha hl hn hu hW ht he)
    hE hB htop le_rfl ((by norm_num : (1:ℝ)/128 ≤ 16).trans hL.radius)
  have hx := excludes («C» := C) (j := Ray.embedding d.heated I hI) hν hB hs hL.heat hlev hL.radius
  exact hL.laws hν hB hs hlev hx
    hact (Law.smooth d.space) hslide hreal (value_real d.heated I hI) hg

theorem contour (hB : Current.BoundedTwist) (hs : Tendsto R U atTop)
    (hN : Tendsto (fun i => (⌊R i⌋₊:ℝ)/Real.exp (t i)) U (𝓝 1)) (hc : Circles G)
    (hp : Supply hν hW τ N)
    {c : ℝ} (hc' : 0 ≤ c) (hshell : ∀ᶠ k in atTop, Contours C S₀ N c k) :
    ∃ b e q B, MirrorLaws ν U R b e q B := by
  obtain ⟨_,_,hh⟩ := physical_contour r hν hS ha hl hn hu hW ht he d I hI hN hB hc' hshell
  obtain ⟨_,hk⟩ := hh.exists
  exact Grid.laws r hν hS ha hl hn hu hW ht he d I hI (R := R) hB hs hN hc hp hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Grid
end
