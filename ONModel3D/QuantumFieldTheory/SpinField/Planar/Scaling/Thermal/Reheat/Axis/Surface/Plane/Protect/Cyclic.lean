module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect.Reducing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Borchers.Nested

/-! A positive-time protected ball makes the ambient window cyclic.
Its stable kernel is invariant under every prepared reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Light.Plane (nested nested_le rectangle mem_rectangle)
open Ultra (operators)
open scoped ComplexInnerProductSpace

variable (χ : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert χ (nested_le U hW) ht
local notation "J" => toWhole χ hW ht
local notation "τ" => time χ (nested_le U hW) ht
local notation "Ω" => origin χ (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

open Cone.Physical (shift shift_time shift_origin shift_zero shift_add away move_ball)
local notation "net" => localNet χ hV ht
local notation "tr[" u "]" => shift χ hW ht u
local notation "nullOn" => Kills χ hV ht

open Metric
open Recovery.Plane.Protect (reducing mem_reducing)
open Cone.Physical (translate_kernel)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Support

def stable (X : H →L[ℂ] H) : ClosedSubmodule ℂ H where
  carrier := {x | ∀ y : ℂ, nullOn X (tr[y] x)}
  zero_mem' := by intro y z _; simp
  add_mem' := by
    intro x u hx hu y z hz
    simp only [map_add,hx y z hz,hu y z hz,add_zero]
  smul_mem' := by
    intro c x hx y z hz
    simp only [map_smul,hx y z hz,smul_zero]
  isClosed' := by
    change IsClosed {x : H | ∀ y z : ℂ, 0 ≤ z.im → X (τ z (tr[y] x)) = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_eq (X.continuous.comp ((τ z).continuous.comp (tr[y]).continuous)) continuous_const

local notation "K" => stable χ hW ht

theorem stable_shift {X : H →L[ℂ] H} {x : H} (hx : x ∈ K X) (u : ℂ) :
    tr[u] x ∈ K X := by
  change ∀ y, nullOn X (tr[y] (tr[u] x))
  intro y
  change nullOn X ((tr[y] * tr[u]) x)
  rw [← shift_add]
  exact hx (y+u)

theorem stable_time {X : H →L[ℂ] H} {x : H} (hx : x ∈ K X) {u : ℂ} (hu : 0 ≤ u.im) :
    τ u x ∈ K X := by
  change ∀ y, nullOn X (tr[y] (τ u x))
  intro y
  rw [show tr[y] (τ u x) = τ u (tr[y] x) from
    DFunLike.congr_fun (shift_time χ hW ht y hu).eq _]
  exact delay χ hV ht (hx y) hu

theorem stable_insert {X : H →L[ℂ] H} (hn : net Set.univ ≤ reducing (K X))
    {P : Light.Patch} {Y : operators Light.Wave.Layer}
    (hP : Light.Plane.Framed V∞ t P) (hY : Light.Wave.On V∞ P Y)
    {x : H} (hx : x ∈ K X) : observe χ hV ht Y x ∈ K X := by
  obtain ⟨u,c,d,_,hu⟩ := (away χ hW ht hP hY 0).exists
  have he := hn (localNet_mono χ hV ht (Set.subset_univ _) hu)
  have hm := ((mem_reducing (K X) _).mp he).1 _ (stable_shift χ hW ht hx u)
  replace hm := stable_shift χ hW ht hm (-(u:ℂ))
  have inv (v : H) : tr[-(u:ℂ)] (tr[(u:ℂ)] v) = v := by
    change (tr[-(u:ℂ)] * tr[(u:ℂ)]) v = v
    rw [← shift_add,neg_add_cancel,shift_zero,one_apply_eq_self]
  change tr[-(u:ℂ)] (tr[(u:ℂ)] (observe χ hV ht Y (tr[-(u:ℂ)] (tr[(u:ℂ)] x)))) ∈ K X at hm
  rwa [inv,inv] at hm

theorem vanish {X : H →L[ℂ] H} (hg : Generation t (realize χ hV ht))
    (hz : X Ω = 0) {r : ℝ} (hr : 0 < r)
    (h : ∀ a, net (ball a r) ≤ reducing (K X)) : X = 0 := by
  have hn : net Set.univ ≤ reducing (K X) := by
    change rectNet t (realize χ hV ht) Set.univ ≤ _
    rw [← hg.eq isOpen_univ]
    exact hg.cover isOpen_univ fun a _ => ⟨_,isOpen_ball,mem_ball_self hr,h a⟩
  have hmem {x : H} (hx : Prepared χ hV ht x) : x ∈ K X := by
    induction hx with
    | vacuum =>
      change ∀ y, nullOn X (tr[y] Ω)
      intro y
      rw [shift_origin]
      exact kills_origin χ hV ht hz
    | delay _ hs ih =>
      exact stable_time χ hW ht ih (by simpa using hs.le)
    | insert _ hs hP hY ih =>
      exact stable_time χ hW ht (stable_insert χ hW ht hn hP hY ih) (by simpa using hs.le)
  have hall : (⊤ : Submodule ℂ H) ≤ (K X).toSubmodule := by
    rw [← prepared_total χ hV ht]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun _ hx => hmem hx)
      (K X).isClosed
  apply ContinuousLinearMap.ext
  intro x
  have hx : x ∈ K X := hall (Submodule.mem_top)
  have he := hx 0 0 (by simp)
  rwa [shift_zero,time_zero,one_apply_eq_self,one_apply_eq_self] at he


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
  apply translate_kernel χ hW ht X (Y x) (c-a)
  filter_upwards [move_ball χ hW ht a c hr hY] with y hy
  have hk := insert χ hV ht (X := X) (x := tr[y] x) (hx y) hδ
    (tr[y] * Y * tr[-y]) (fun u hu =>
      (VonNeumannAlgebra.mem_commutant_iff.mp hX _ (h u hu _ hy)).symm)
  have he : (tr[y] * Y * tr[-y]) (tr[y] x) = tr[y] (Y x) := by
    change ((tr[y] * Y * tr[-y]) * tr[y]) x = _
    rw [mul_assoc,← shift_add,neg_add_cancel,shift_zero,mul_one]
    rfl
  rw [he] at hk
  exact hk

theorem commutant_separating {D : Set ℂ} (hg : Generation t (realize χ hV ht))
    (hd : Room χ hW ht D) {X : H →L[ℂ] H}
    (hX : X ∈ (net D).commutant) (hz : X Ω = 0) : X = 0 := by
  obtain ⟨c,r,δ,hr,hδ,h⟩ := hd
  apply vanish χ hW ht hg hz (half_pos hr)
  intro a Y hY
  exact (mem_reducing (K X) Y).mpr ⟨local_invariant χ hW ht hX hr hδ h a hY,
    local_invariant χ hW ht hX hr hδ h a (star_mem hY)⟩

theorem cyclic {D : Set ℂ} (hg : Generation t (realize χ hV ht)) (hd : Room χ hW ht D) :
    Cyclic (net D) Ω := by
  let A := (net D).commutant
  have hp : 1 - projection A Ω = 0 := by
    apply commutant_separating χ hW ht hg hd (A.sub_mem A.one_mem (projection_mem A Ω))
    rw [sub_apply,one_apply_eq_self,projection_fixed A Ω (home A Ω),sub_self]
  simpa only [A,VonNeumannAlgebra.commutant_commutant] using Lower.Splitting.cyclic_of_projection hp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect
end
