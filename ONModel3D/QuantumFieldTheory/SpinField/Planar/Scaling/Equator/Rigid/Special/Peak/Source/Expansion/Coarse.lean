module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Off the diagonal the direct charges already suffice for
a uniform Taylor estimate, without a vacuum subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}
    {F : Frame} {S : Schedule F.ν B} {a l q x b u v t : ℝ}
    {z : Site} {f g ω : Point 2 → ℝ}

def Schedule.charge (S : Schedule ν B) (b : ℝ) :=
  S.N * (S.full*b^(-(4:ℝ))) * (S.full*b^(-(4:ℝ)))

theorem Line.charge (h : Line F S a l q x b u v z f g ω) (ht : |t| ≤ 1/2) :
    |response F a u v z f g ω t| ≤ S.charge b := by
  have hh := half_mem ht
  have hf := h.segment.positive _ hh
  have hu := comparison h.slice h.ready rfl h.small S.exponent h.slow S.edge S.pos hf
    S.holder (h.regular _ hh 0 (by simp)) (h.unit 0 (by simp)) h.left
  have hv := comparison h.slice h.ready rfl h.small S.exponent h.slow S.edge S.pos hf
    S.holder (h.regular _ hh z (by simp)) (h.unit z (by simp)) h.right
  rw [response,Cloud.pair_leg]
  exact (h.pairing _ hh).cov hu.1 hv.1

theorem coarse (S : Schedule ν B) (b : ℝ) :
    ∃ L > (0:ℝ), ∃ K : ℝ, ∀ {F : Frame} (he : F.ν = ν)
      {a l q x u v : ℝ} {z : Site} {f g ω : Point 2 → ℝ},
      Line F (he.symm ▸ S) a l q x b u v z f g ω → l ≤ L →
      Taylor K (response F a u v z f g ω) := by
  by_cases hb : 0 < b
  · let κ := min 1 (S.σ/2)
    have hk : 0 < κ := lt_min one_pos (half_pos S.exponent.1)
    obtain ⟨C,_,hc⟩ := transfer hk
    let M := max (max 1 (S.ceiling 0)) (max S.error (S.charge b * S.M^2))
    have hm : 1 ≤ M := (le_max_left ..).trans (le_max_left ..)
    refine ⟨b^(power κ),rpow_pos_of_pos hb _,
      price (C*M) (2*(S.M+S.M)) * b^(-5+κ/2),?_⟩
    intro F he a l q x u v z f g ω h hl
    subst ν
    have ha := hc h (min_le_right 1 _) hl (V := 0) (D := 0) (by simp) hm
      ((le_max_right ..).trans (le_max_left ..)) ((le_max_left ..).trans (le_max_right ..))
    refine Taylor.congr (ha ?_) (fun _ _ => sub_zero _)
    intro t ht
    rw [sub_zero]
    refine (mul_le_mul_of_nonneg_right (h.charge ht) (sq_nonneg _)).trans ?_
    refine ((le_max_right ..).trans (le_max_right ..) : S.charge b*S.M^2 ≤ M).trans ?_
    exact le_mul_of_one_le_right (zero_le_one.trans hm)
      (one_le_rpow_of_pos_of_le_one_of_nonpos hb h.range.1.2
        (by linarith only [show κ ≤ 1 from min_le_left ..]))
  refine ⟨1,one_pos,0,?_⟩
  intro F he a l q x u v z f g ω h
  exact (hb h.range.1.1).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
