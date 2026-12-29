module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Split
import UniqueCFT.Analysis.Modular.Exchange
import Mathlib.Tactic.Linarith

/-! Vacuum independence from spatial separation on the physical plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le origin localNet Hilbert)
open UniqueCFT.Modular (eq_of_vacuum)
open Lower.Splitting (pair rep_pair norm_pair)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)

include hS ha hl hn he in
/-- Each bounded open window admits a separated ball whose nonzero local
operators have nonzero vacuum products with those in the window. -/
theorem independent {D : Set ℂ} (hD : IsOpen D) (hne : D.Nonempty)
    (hb : Bornology.IsBounded D) :
    ∃ E : Set ℂ, IsOpen E ∧ E.Nonempty ∧ Bornology.IsBounded E ∧
      ∀ X ∈ N D, ∀ Y ∈ N E, X (Y Ω) = 0 → X = 0 ∨ Y = 0 := by
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0 : ℂ)
  let B := Metric.ball (0 : ℂ) (R+1)
  have hDB : closure D ⊆ B := (closure_minimal hR Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by linarith))
  have hB : IsOpen B := Metric.isOpen_ball
  have hbB : Bornology.IsBounded B := Metric.isBounded_ball
  obtain ⟨p,hp⟩ := nonempty_compl.mpr hbB.isCompact_closure.ne_univ
  obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl p hp
  let E := Metric.ball p (r/2)
  have hsep (x : ℂ) (hx : x ∈ closure E) (y : ℂ) (hy : y ∈ B) : r/2 ≤ dist x y := by
    have hpx := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
    have hpy : r ≤ dist y p := le_of_not_gt fun h =>
      (hrB (Metric.mem_ball.mpr h)) (subset_closure hy)
    have htri := dist_triangle y x p
    rw [dist_comm y x] at htri
    linarith
  have hEB : Disjoint E B := disjoint_left.mpr fun x hx hy => by
    have h := hsep x (subset_closure hx) x hy
    rw [dist_self] at h
    linarith
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball
  refine ⟨E,Metric.isOpen_ball,Metric.nonempty_ball.mpr (by linarith),hbE,?_⟩
  intro X hX Y hY hzero
  obtain ⟨R',hR'⟩ := (hb.union hbE).subset_ball (0 : ℂ)
  let C := Metric.ball (0 : ℂ) R'
  have hC : IsOpen C := Metric.isOpen_ball
  have hbC : Bornology.IsBounded C := Metric.isBounded_ball
  have hcy := Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hW ht he
  have hext : Lower.Surface.ExteriorTest hν (nested_le U hW) (ht.mono_left hu) :=
    Lower.Duality.exterior_actual hν hW (ht.mono_left hu)
  have hfar := (hcy (closure C)ᶜ isClosed_closure.isOpen_compl
    (nonempty_compl.mpr hbC.isCompact_closure.ne_univ)).mono
      (hext.apart hC (disjoint_compl_left.mono_right subset_closure))
  have hmono := Light.Plane.localNet_mono hν (nested_le U hW) (ht.mono_left hu)
  have hXC : X ∈ N C := hmono (subset_union_left.trans hR') hX
  have hYC : Y ∈ N C := hmono (subset_union_right.trans hR') hY
  have hXY : X * Y = 0 := eq_of_vacuum hfar (mul_mem hXC hYC) (zero_mem _) (by
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, zero_apply]
      using hzero)
  obtain ⟨e,heq⟩ := Recovery.Plane.Physical.tensor hν hS ha hl hn hu hW ht he hD hne hB hbB hDB
  have hrep u v : pair (X u) (Y v) = 0 := by
    let w := e.symm (pair u v)
    have hw : e w = pair u v := e.apply_symm_apply _
    rw [← rep_pair, ← hw, ← heq X hX Y ((hext.apart hB hEB) hY),
      ← mul_apply_eq_comp, hXY, zero_apply, map_zero]
  by_contra! hnonzero
  obtain ⟨u,hu'⟩ : ∃ u, X u ≠ 0 := by
    by_contra! h
    exact hnonzero.1 (ContinuousLinearMap.ext h)
  obtain ⟨v,hv'⟩ : ∃ v, Y v ≠ 0 := by
    by_contra! h
    exact hnonzero.2 (ContinuousLinearMap.ext h)
  have hnorm : ‖pair (X u) (Y v)‖ = 0 := by rw [hrep, norm_zero]
  rw [norm_pair] at hnorm
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hu') (norm_ne_zero_iff.mpr hv')) hnorm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
