module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Definition
import UniqueCFT.Analysis.Modular.Exchange
import Mathlib.Tactic.Linarith

/-! Spatial splitting and local cyclicity propagate membership in an
algebra from one exterior patch to the whole open exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame

open Equator.Loop.Time
open Light.Plane (rectangle)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.GNS.Spectrum.Completion (Generated)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Equator.Rigid.Special.Axis.MagneticNet
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Set

variable {Ω : H} {N : Set ℂ → VonNeumannAlgebra H} {T : Translation H}
    {C : ℂ → H →L[ℂ] H} (P : Frame Ω N T C) (hA : Light.Symmetry.Ambient Ω N)

open Charge (fill exterior_cover)
open Lower.Splitting (pair rep_pair norm_pair)
open UniqueCFT.Modular (eq_of_vacuum)
open UniqueCFT.Modular.Inclusion (StandardAt)
open UniqueCFT.Geometry.Pulse (develop)
open UniqueCFT.Entropy.Pulse (planeNet_open)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Metric

include P hA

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
  have hcy := P.cyclic
  have hfar := (hcy (closure C)ᶜ isClosed_closure.isOpen_compl
    (nonempty_compl.mpr hbC.isCompact_closure.ne_univ)).mono
      (hA.localize hC (disjoint_compl_left.mono_right subset_closure))
  have hmono := P.generated.mono
  have hXC : X ∈ N C := hmono (subset_union_left.trans hR') hX
  have hYC : Y ∈ N C := hmono (subset_union_right.trans hR') hY
  have hXY : X * Y = 0 := eq_of_vacuum hfar (mul_mem hXC hYC) (zero_mem _) (by
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, zero_apply]
      using hzero)
  obtain ⟨e,heq⟩ := hA.spatial hD hne hB hbB hDB
  have hrep u v : pair (X u) (Y v) = 0 := by
    let w := e.symm (pair u v)
    have hw : e w = pair u v := e.apply_symm_apply _
    rw [← rep_pair, ← hw, ← heq X hX Y ((hA.localize hB hEB) hY),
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

theorem standard_plane {A : Set ℂ} (ha' : IsOpen A) (hne : A.Nonempty)
    (hb : Bornology.IsBounded A) : StandardAt (N A) Ω := by
  have hcy := P.cyclic
  exact ⟨hcy _ ha' hne,(hcy (closure A)ᶜ isClosed_closure.isOpen_compl
    (nonempty_compl.mpr hb.isCompact_closure.ne_univ)).mono
      (hA.localize ha' (disjoint_compl_left.mono_right subset_closure))⟩

theorem plane_fill {D : Subgroup (Motion H)}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (Set.range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω)
    (hm : ∀ u : D, ∀ A, IsOpen A → conjugate u.val (N A) ≤ N A)
    {A B : Set ℂ} (ha' : IsOpen A) (hb : IsOpen B) (hB : Bornology.IsBounded B)
    (hi : (A ∩ B).Nonempty) {L : VonNeumannAlgebra H} (hL : N A ≤ L)
    (hfixed : ∀ X ∈ N B, (∀ u : D, u.val.conjStarAlgEquiv X = X) → X ∈ L) :
    N B ≤ L := by
  have hs {J : Set ℂ} := P.standard_plane hA (A := J)
  have ht' := P.generated.mono
  have hI : Bornology.IsBounded (A ∩ B) := hB.subset inter_subset_right
  obtain ⟨E,hE,hne,hbE,hsep⟩ :=
    P.independent hA (ha'.inter hb) hi hI
  exact fill hd hcompact hΩ (hs (ha'.inter hb) hi hI) (hs hE hne hbE)
    (fun u => hm u _ (ha'.inter hb)) (fun u => hm u _ hE) hsep
    (hs hb (hi.mono inter_subset_right) hB).2 (fun u => hm u _ hb)
    (ht' inter_subset_right) ((ht' inter_subset_left).trans hL) hfixed

theorem fill_exterior {D : Subgroup (Motion H)}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (Set.range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω)
    (hm : ∀ u : D, ∀ A, IsOpen A → conjugate u.val (N A) ≤ N A)
    {w : ℂ} {r : ℝ} (hr : 0 < r) {L : VonNeumannAlgebra H}
    (hstart : ∃ A : Set ℂ, IsOpen A ∧ (A ∩ (Metric.closedBall w r)ᶜ).Nonempty ∧ N A ≤ L)
    (hfixed : ∀ x ∈ (Metric.closedBall w r)ᶜ,
      ∃ B : Set ℂ, IsOpen B ∧ x ∈ B ∧ Bornology.IsBounded B ∧
        ∀ X ∈ N B, (∀ u : D, u.val.conjStarAlgEquiv X = X) → X ∈ L) :
    N (Metric.closedBall w r)ᶜ ≤ L := by
  have hg := P.generated
  refine hg.generate _ _ Metric.isClosed_closedBall.isOpen_compl
    (exterior_cover hr (fun A => N A ≤ L) hstart ?_)
  intro x hx
  obtain ⟨B,hB,hxB,hb,hf⟩ := hfixed x hx
  refine ⟨B,hB,hxB,fun A hA' hi hL => ?_⟩
  exact P.plane_fill hA hd hcompact hΩ hm hA' hB hb hi hL hf

theorem localize_disk {D : Subgroup (Motion H)}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (Set.range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω)
    (hm : ∀ u : D, ∀ A, IsOpen A → conjugate u.val (N A) ≤ N A)
    {r R : ℝ} (hr : 0 < r) (hR : r < R) {L : VonNeumannAlgebra H}
    (hstart : ∃ A : Set ℂ, IsOpen A ∧ (A ∩ (closedBall 0 r)ᶜ).Nonempty ∧ N A ≤ L.commutant)
    (hfixed : ∀ x ∈ (closedBall (0 : ℂ) r)ᶜ,
      ∃ B : Set ℂ, IsOpen B ∧ x ∈ B ∧ Bornology.IsBounded B ∧
        ∀ X ∈ P.model.net.alg (develop B), (∀ u : D, u.val.conjStarAlgEquiv X = X) → X ∈ L.commutant) :
    L ≤ P.model.net.alg (develop (ball 0 R)) := by
  have hp {V : Set ℂ} (hV : IsOpen V) : P.model.net.alg (develop V) = N V :=
    (planeNet_open _ hV).symm.trans (P.section_eq hV)
  have hcomm : N (closedBall 0 r)ᶜ ≤ L.commutant := by
    refine P.fill_exterior hA hd hcompact hΩ hm hr hstart ?_
    intro x hx
    obtain ⟨B,hB,hxB,hb,hf⟩ := hfixed x hx
    rw [hp hB] at hf
    exact ⟨B,hB,hxB,hb,hf⟩
  have ho := P.outer
    (A := closedBall (0 : ℂ) r) (B := ball 0 R) isBounded_closedBall isOpen_ball
    (nonempty_ball.mpr (hr.trans hR)) (by
      rw [isClosed_closedBall.closure_eq]
      exact closedBall_subset_ball hR)
  rw [isClosed_closedBall.closure_eq] at ho
  rw [hp isOpen_ball]
  exact L.commutant_commutant.ge.trans ((anti hcomm).trans ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame
end
