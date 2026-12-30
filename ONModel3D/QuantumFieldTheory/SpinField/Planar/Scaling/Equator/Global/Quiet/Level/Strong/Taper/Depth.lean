module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Disc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Chart
import Mathlib.Tactic.Linarith

/-! A signed depth for the common condition. Between the two
endpoints the first circle determines the depth all by itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open Strong.Opening (inset lip_shift)
open Refined.Cell (Seam)

def distance (p : ℝ) (z : ℂ) :=
  min (4*p-‖z‖) (min (dist z (pole p 1)-span p) (span p-dist z (pole p (-1))))

theorem signed (hp : p ∈ Chord.small) (hz : ‖z‖ ≤ p) :
    distance p z = dist z (pole p 1)-span p := by
  have h₁ := dist_triangle z 0 (pole p 1)
  rw [dist_zero_right,dist_zero_left,norm_pole hp abs_one] at h₁
  have h₂ : dist z (pole p 1) + dist z (pole p (-1)) ≤ 2*span p := by
    refine (sq_le_sq₀ (add_nonneg dist_nonneg dist_nonneg)
      (mul_nonneg (by norm_num) (span_pos hp).le)).mp ?_
    linarith only [dist_pole p abs_one z,dist_pole p (by norm_num : |(-1:ℝ)| = 1) z,
      pow_le_pow_left₀ (norm_nonneg _) hz 2,
      sq_nonneg (dist z (pole p 1)-dist z (pole p (-1)))]
  rw [distance,min_eq_left (show dist z (pole p 1)-span p ≤ span p-dist z (pole p (-1))
    by linarith only [h₂]),min_eq_right]
  linarith only [h₁,height_span p,hz,hp.1]

theorem initial (hp : p ∈ Chord.small) :
    inset (distance p) 0 = Chord.cap p (-12) ∩ Chord.cap p 12 := by
  ext z
  change 0 < min (4*p-‖z‖) (min _ _) ↔ _
  rw [lt_min_iff,lt_min_iff,sub_pos,sub_pos,sub_pos]
  by_cases h : z ∈ domain p
  · rw [mem_inter_iff,lower_mem hp h,upper_mem hp h,and_iff_right (domain_norm h)]
  exact ⟨fun hi => (h (mem_ball_zero_iff.mpr hi.1)).elim,fun hi => (h hi.1.1).elim⟩

theorem lip_dist (a : ℂ) : LipschitzWith 1 (fun z : ℂ => dist z a) :=
  lipschitzWith_iff_dist_le_mul.mpr fun z w => by
    rw [Real.dist_eq]
    simpa using abs_dist_sub_le z w a

theorem lip_opposite {f : ℂ → ℝ} (h : LipschitzWith 1 f) (a : ℝ) :
    LipschitzWith 1 (fun z => a-f z) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun z w => ?_
  rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm,← Real.dist_eq]
  exact h.dist_le_mul _ _

theorem distance_lip (p : ℝ) : LipschitzWith 1 (distance p) := by
  have hn : LipschitzWith 1 (fun z : ℂ => ‖z‖) := by
    simpa only [dist_zero_right] using lip_dist 0
  unfold distance
  simpa only [max_self] using (lip_opposite hn (4*p)).min
    ((lip_shift (lip_dist (pole p 1)) (span p)).min
      (lip_opposite (lip_dist (pole p (-1))) (span p)))

open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join Apart)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T d C : ℝ}

local notation "𝓜" => planeNet G.net


theorem distance_rim (m : Seamless 𝓜) (hp : p ∈ Chord.small) (hs : s ∈ Ioo (0:ℝ) p) :
    Seam 𝓜 {z | distance p z = s} := by
  have h₁ := Refined.Cell.circle m 0 (show 0 < 4*p-s by linarith only [hp.1,hs.2])
  have h₂ := Refined.Cell.circle m (pole p 1) (add_pos (span_pos hp) hs.1)
  have h₃ := Refined.Cell.circle m (pole p (-1)) (show 0 < span p-s by
    linarith only [hs.2,hp.2,(height_mem hp).1,height_span p])
  refine (h₁.union (h₂.union h₃)).mono m ?_
    (isClosed_eq (distance_lip p).continuous continuous_const)
  rintro z (hz : distance p z = s)
  rw [distance] at hz
  rcases min_choice (4*p-‖z‖) (min (dist z (pole p 1)-span p) (span p-dist z (pole p (-1))))
    with he|he
  · left
    rw [mem_sphere,dist_zero_right]
    linarith only [he.symm.trans hz]
  have hu := he.symm.trans hz
  rcases min_choice (dist z (pole p 1)-span p) (span p-dist z (pole p (-1))) with hl|hl
  · exact .inr (.inl (mem_sphere.mpr (by linarith only [hl.symm.trans hu])))
  exact .inr (.inr (mem_sphere.mpr (by linarith only [hl.symm.trans hu])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
