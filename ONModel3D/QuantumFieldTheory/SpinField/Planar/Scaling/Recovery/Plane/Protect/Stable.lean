module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect.Reducing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Generation

/-! The joint kernel of the upper time orbit and all spatial translates. -/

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

/-- All spacetime translates of a vector are annihilated by the reading. -/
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

local notation "K" => stable hν hW ht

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
    DFunLike.congr_fun (shift_time hν hW ht y hu).eq _]
  exact delay hν hV ht (hx y) hu

theorem stable_insert {X : H →L[ℂ] H} (hn : net Set.univ ≤ reducing (K X))
    {P : Light.Patch} {Y : operators Light.Wave.Layer}
    (hP : Light.Plane.Framed V∞ t P) (hY : Light.Wave.On V∞ P Y)
    {x : H} (hx : x ∈ K X) : observe hν hV ht Y x ∈ K X := by
  obtain ⟨u,c,d,_,hu⟩ := (away hν hW ht hP hY 0).exists
  have he := hn (Light.Plane.localNet_mono hν hV ht (Set.subset_univ _) hu)
  have hm := ((mem_reducing (K X) _).mp he).1 _ (stable_shift hν hW ht hx u)
  replace hm := stable_shift hν hW ht hm (-(u:ℂ))
  have inv (v : H) : tr[-(u:ℂ)] (tr[(u:ℂ)] v) = v := by
    change (tr[-(u:ℂ)] * tr[(u:ℂ)]) v = v
    rw [← shift_add,neg_add_cancel,shift_zero,one_apply_eq_self]
  change tr[-(u:ℂ)] (tr[(u:ℂ)] (observe hν hV ht Y (tr[-(u:ℂ)] (tr[(u:ℂ)] x)))) ∈ K X at hm
  rwa [inv,inv] at hm

theorem vanish {X : H →L[ℂ] H} (hg : Generation hν hV ht)
    (hz : X Ω = 0) {r : ℝ} (hr : 0 < r)
    (h : ∀ a, net (ball a r) ≤ reducing (K X)) : X = 0 := by
  have hn : net Set.univ ≤ reducing (K X) := by
    rw [← hg.eq isOpen_univ]
    exact hg.cover isOpen_univ fun a _ => ⟨_,isOpen_ball,mem_ball_self hr,h a⟩
  have hmem {x : H} (hx : Prepared hν hV ht x) : x ∈ K X := by
    induction hx with
    | vacuum =>
      change ∀ y, nullOn X (tr[y] Ω)
      intro y
      rw [shift_origin]
      exact kills_origin hν hV ht hz
    | delay _ hs ih =>
      exact stable_time hν hW ht ih (by simpa using hs.le)
    | insert _ hs hP hY ih =>
      exact stable_time hν hW ht (stable_insert hν hW ht hn hP hY ih) (by simpa using hs.le)
  have hall : (⊤ : Submodule ℂ H) ≤ (K X).toSubmodule := by
    rw [← Light.Plane.prepared_total hν hV ht]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun _ hx => hmem hx)
      (K X).isClosed
  apply ContinuousLinearMap.ext
  intro x
  have hx : x ∈ K X := hall (Submodule.mem_top)
  have he := hx 0 0 (by simp)
  rwa [shift_zero,Light.Plane.time_zero,one_apply_eq_self,one_apply_eq_self] at he


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect
end
