module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Ball

/-! A small real-time orbit inside a window suffices for the vacuum to be cyclic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect

open Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light (Index mesh)
open Light.Ultra (operator operators vector)
open Light.Plane (nested nested_le Hilbert toWhole observe time count family Whole)
open Cone.Ray (Ambient smooth)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "τ" => time hν (nested_le U hW) ht
local notation "Ω" => Light.Plane.origin hν (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

open Light.Plane (origin Prepared localNet rectangle)
open Cone.Physical
local notation "net" => localNet hν hV ht
local notation "tr[" u "]" => shift hν hW ht u
local notation "nullOn" => Kills hν hV ht
open Metric
open Lower.Surface (Generation)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Support
local notation "K" => stable hν hW ht

/-- The window contains all short real-time translates of one spatial ball. -/
def Room (D : Set ℂ) : Prop :=
  ∃ (c : ℂ) (r δ : ℝ), 0 < r ∧ 0 < δ ∧ ∀ u : ℝ, |u| < δ →
    ∀ Y ∈ net (ball c r), τ (u:ℂ) * Y * τ (-(u:ℂ)) ∈ net D

theorem local_invariant {D : Set ℂ} {X : H →L[ℂ] H}
    (hX : X ∈ (net D).commutant) {c : ℂ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (h : ∀ u : ℝ, |u| < δ → ∀ Y ∈ net (ball c r),
      τ (u:ℂ) * Y * τ (-(u:ℂ)) ∈ net D)
    (a : ℂ) {Y : H →L[ℂ] H} (hY : Y ∈ net (ball a (r/2)))
    (x : H) (hx : x ∈ K X) : Y x ∈ K X := by
  change ∀ v z : ℂ, 0 ≤ z.im → X (τ z (tr[v] (Y x))) = 0
  apply translate_kernel hν hW ht X (Y x) (c-a)
  filter_upwards [move_ball hν hW ht a c hr hY] with y hy
  have hk := insert hν hV ht (X := X) (x := tr[y] x) (hx y) hδ
    (tr[y] * Y * tr[-y]) (fun u hu =>
      (VonNeumannAlgebra.mem_commutant_iff.mp hX _ (h u hu _ hy)).symm)
  have he : (tr[y] * Y * tr[-y]) (tr[y] x) = tr[y] (Y x) := by
    change ((tr[y] * Y * tr[-y]) * tr[y]) x = _
    rw [mul_assoc,← shift_add,neg_add_cancel,shift_zero,mul_one]
    rfl
  rw [he] at hk
  exact hk

theorem commutant_separating {D : Set ℂ} (hg : Generation hν hV ht)
    (hd : Room hν hW ht D) {X : H →L[ℂ] H}
    (hX : X ∈ (net D).commutant) (hz : X Ω = 0) : X = 0 := by
  obtain ⟨c,r,δ,hr,hδ,h⟩ := hd
  apply vanish hν hW ht hg hz (half_pos hr)
  intro a Y hY
  exact (mem_reducing (K X) Y).mpr ⟨local_invariant hν hW ht hX hr hδ h a hY,
    local_invariant hν hW ht hX hr hδ h a (star_mem hY)⟩

theorem cyclic {D : Set ℂ} (hg : Generation hν hV ht) (hd : Room hν hW ht D) :
    Cyclic (net D) Ω := by
  let A := (net D).commutant
  have hp : 1 - projection A Ω = 0 := by
    apply commutant_separating hν hW ht hg hd (A.sub_mem A.one_mem (projection_mem A Ω))
    rw [sub_apply,one_apply_eq_self,projection_fixed A Ω (home A Ω),sub_self]
  simpa only [A,VonNeumannAlgebra.commutant_commutant] using Lower.Splitting.cyclic_of_projection hp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect
end
