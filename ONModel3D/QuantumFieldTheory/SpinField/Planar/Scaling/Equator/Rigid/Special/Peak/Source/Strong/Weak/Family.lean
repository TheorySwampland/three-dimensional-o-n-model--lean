module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weak.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale the fixed chart density through the closed unit interval. The three bounded length probes all use the same uniform envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Motion (unitField roundLog)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}
variable {w : Point 2 → ℝ}

theorem whole (h : Optics.Whole f) (hT : T ∈ Icc (0:ℝ) 1) : Optics.Whole (T • f) := by
  obtain ⟨M,hM,hf⟩ := h
  refine ⟨M,hM,hf.size,hM,hf.fixed,fun i => Fin.elim0 i,hf.measurable.const_smul T,?_⟩
  intro p
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hT.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hT.2).trans (hf.bound p)

theorem test (h : Test f ω H y) (hT : T ∈ Icc (0:ℝ) 1) (hs : |s| ≤ 1) :
    Test (T • f) (offset ω s) (H+1) y := by
  refine ⟨whole h.whole hT,?_,contDiff_const.smul h.smooth,
    h.continuous.add continuous_const,by linarith only [h.size],
    (abs_add_le ..).trans (add_le_add h.length hs),?_⟩
  · intro p
    exact ⟨mul_nonneg hT.1 (h.bounded p).1,(mul_le_of_le_one_left
      (h.bounded p).1 hT.2).trans (h.bounded p).2⟩
  intro z hz p hp
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_nonneg hT.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hT.2).trans
    ((h.varies z hz p hp).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      dist_nonneg))

structure Family (d H : ℝ) : Prop where
  size : 201 ≤ H
  test : ∀ p : Point 2, radius p ≤ 2 → ∀ y : Point 2, radius y ≤ 2 →
    ∀ T ∈ Icc (0:ℝ) 1, ∀ s : ℝ, |s| ≤ 1 →
      Check (T • density d 1 p) (offset (logSize 1 p) s) H y
  bound : ∀ p : Point 2, radius p ≤ 2 → ∀ y : Point 2, ‖y‖ ≤ 1 →
    ∀ s : ℝ, |s| ≤ 1 → |offset (logSize 1 p) s y| ≤ H

theorem family (hd : d ∈ Icc 2 3) : ∃ H : ℝ, Family d H := by
  obtain ⟨H,hH,ht⟩ := tests hd
  refine ⟨H+1,by linarith only [hH],?_,?_⟩
  · intro p hp y hy T hT s hs
    have he := ht _ le_rfl p hp
    exact ⟨test (he 0 (by simp [radius])) hT hs,
      test (he y (by linarith only [hy])) hT hs⟩
  intro p hp y hy s hs
  exact (abs_add_le ..).trans (add_le_add ((log_local (le_refl 1) hp
    (by linarith only [hy] : ‖y‖ ≤ 5*1)).trans hH) hs)

theorem amplify (hd : d ∈ Icc 2 3) (hp : radius y ≤ 2) (hT : 0 ≤ T) :
    ∀ z, (T • density d 1 y) z ≤ T*ceiling :=
  fun z => mul_le_mul_of_nonneg_left (Strong.range hd 1 hp z).2 hT

theorem polynomial (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (t : Test f ω H 0) (hy : y ≠ 0) (s : ℝ) :
    let Y := fun v => compactPair A φ f (offset ω v) 0 y
    Y s - Y 0 = (s^2+s)/2*(Y 1-Y 0) + (s^2-s)/2*(Y (-1)-Y 0) := by
  intro Y
  have ht (v : ℝ) := fixed_limit h A
    (show Test f (offset ω v) (H+|v|) 0 from
      ⟨t.whole,t.bounded,t.smooth,t.continuous.add continuous_const,
        t.size.trans (le_add_of_nonneg_right (abs_nonneg _)),
        (abs_add_le ..).trans (add_le_add t.length le_rfl),
        fun z hz p hp => (t.varies z hz p hp).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (abs_nonneg _)) dist_nonneg)⟩) hy
  refine tendsto_nhds_unique ((ht s).sub (ht 0))
    (((((ht 1).sub (ht 0)).const_mul ((s^2+s)/2)).add
      (((ht (-1)).sub (ht 0)).const_mul ((s^2-s)/2))).congr fun q => ?_)
  simp only [Cloud.fixedPair,Cloud.combined,Cloud.coefficientValue,offset]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak
end
