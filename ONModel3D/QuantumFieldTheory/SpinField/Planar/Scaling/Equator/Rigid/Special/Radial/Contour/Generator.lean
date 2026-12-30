module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The infinitesimal special motion of the label can be tested
after any additional positive heat. The incoming label itself has
two strictly positive heat parameters behind the testing plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour

open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical
open Real (log exp)
open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {a t u : ℝ} {x w : H}

variable (h : Heats J l p)
include h

theorem wave_prepared (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) (x : H) :
    ∃ b > (0:ℝ), ∃ c > (0:ℝ), ∃ y,
      wave J l p a x t = p (a/4/2) (p b (J.push (p c) y)) := by
  have ht₀ : 0 < 2-t := by linarith only [ht.2]
  have hb : 0 < front a t - a/4 - a/4/2 := by
    have hf : a/2 ≤ front a t := (div_le_div_of_nonneg_left ha.le ht₀
      (by linarith only [ht.1] : 2-t ≤ 2))
    linarith only [hf,ha]
  refine ⟨_,hb,_,mul_pos (Real.exp_pos (-log (scale a t))) (last_pos ht),l (log (scale a t)) x,?_⟩
  rw [wave,h.down _ (last_pos ht).le,← h.add _ _ (by positivity) hb.le,
    add_sub_cancel]

private theorem reverse (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u)
    (hu' : a*u < 1) (x : H) :
    J.push (p u) (p (a/4) (wave J l p a x t)) =
      p (a/4) (wave J l p a x (t-a*u)) := by
  have ht₀ : 0 < 2-t := by linarith only [ht.2]
  have hu₀ : 0 < 2-(t-a*u) := by linarith only [ht₀,mul_nonneg ha.le hu]
  have hg : 0 < front a (t-a*u) - a/4 := by
    rw [front,sub_pos,lt_div_iff₀ hu₀]
    nlinarith only [mul_lt_mul_of_pos_left (show 2-(t-a*u) < 4 by
      linarith only [ht.1,hu']) ha]
  have he : 1+front a t*u = (2-(t-a*u))/(2-t) := by
    rw [front]
    field_simp
    ring
  rw [uncut h ha ht,exchange_cell h (show 0 < front a t from div_pos ha ht₀).le hu (scale_pos ha ht)
    (last_pos ht).le,he,wave,← h.add _ _ (by positivity) hg.le,add_sub_cancel]
  have e₁ : front a t / ((2-(t-a*u))/(2-t)) = front a (t-a*u) := by
    unfold front
    field_simp
  have e₂ : scale a t / ((2-(t-a*u))/(2-t))^2 = scale a (t-a*u) := by
    unfold scale
    field_simp
  have e₃ : scale a t * u / ((2-(t-a*u))/(2-t)) + last t = last (t-a*u) := by
    unfold scale last
    field_simp
    ring
  rw [e₁,e₂,e₃]

theorem wave_generator (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1)
    (hw : HasDerivAt (wave J l p a x) w t) :
    HasDerivWithinAt (fun u => J.push (p u) (p (a/4) (wave J l p a x t)))
      ((-a) • p (a/4) w) (Ici 0) 0 := by
  let f (r : ℝ) := t-a*r
  have hf : HasDerivAt f (-a) 0 := by
    simpa only [mul_one] using! ((hasDerivAt_id' (0:ℝ)).const_mul a).const_sub t
  have ht' : f 0 = t := by simp [f]
  have hv := ((p (a/4)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hw
  rw [← ht'] at hv
  refine (hv.scomp 0 hf).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  have he : ∀ᶠ r : ℝ in 𝓝 0, a*r < 1 :=
    ((continuous_const.mul continuous_id).tendsto 0).eventually_lt_const
      (show a*(0:ℝ) < 1 by simp)
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with u hu hu'
  exact reverse h ha ht hu hu' x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour
end
