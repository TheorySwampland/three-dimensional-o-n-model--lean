module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Mobius.Topology
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Mobius.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Base
public import Mathlib.Analysis.Normed.Module.Convex

/-! Transport the outer disk through a normalized chart. Strict nesting follows from a physical inclusion and a contraction toward the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius

open Metric Real Set
open scoped ComplexConjugate Topology Pointwise

variable {a b k r s t θ α : ℝ} {z w c d : ℂ}

open Refined.Latitude (belt widths)

theorem openChart (h : Small a b) : OpenChart (map a b) :=
  ⟨h.injective,fun _ hs => h.opened hs,fun _ hs => h.closed hs⟩

def Frames (θ : ℝ) (g : ℂ → ℂ) (r : ℝ) :=
  normal (Level.orbit (θ,r)) g '' pattern θ r

variable {g : ℂ → ℂ}

private theorem inside (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (hrs : r < s)
    (hh : Convex ℝ (Frames θ g r)) (hz : (0:ℂ) ∈ Frames θ g r)
    (hc : OpenChart (normal (Level.orbit (θ,s)) g)) :
    closure (Frames θ g s) ⊆ Frames θ g r := by
  unfold Frames
  rw [hc.closed _ ((pattern_sleeve ht).outer s hs)]
  rintro _ ⟨z,hz',rfl⟩
  let k := Level.orbit (θ,r)
  let u := Level.orbit (θ,s)
  have hk : 0 < k := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have hu : 0 < u := orbit_pos (z := (θ,s)) ⟨ht,hs⟩
  have h₁ : ‖z‖ ≤ (7-s)/u := by
    have he := closure_ball_subset_closedBall hz'
    rwa [mem_closedBall,dist_zero_right] at he
  have h₂ : ‖u • z‖ < 7-r := by
    rw [norm_smul,Real.norm_of_nonneg hu.le,mul_comm]
    exact ((le_div_iff₀ hu).mp h₁).trans_lt (sub_lt_sub_left hrs _)
  have h₃ : k⁻¹ • (u • z) ∈ pattern θ r := by
    rw [pattern,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hk).le]
    exact (inv_mul_eq_div _ _).trans_lt (div_lt_div_of_pos_right h₂ hk)
  have h₄ : k⁻¹ • g (u • z) ∈ Frames θ g r := by
    refine ⟨_,h₃,?_⟩
    change k⁻¹ • g (k • k⁻¹ • u • z) = _
    rw [smul_inv_smul₀ hk.ne']
  have ht' : k/u ∈ Icc (0:ℝ) 1 := ⟨(div_pos hk hu).le,
    (div_le_one hu).mpr (grow_orbit ht hr hs hrs)⟩
  have he := hh.smul_mem_of_zero_mem hz h₄ ht'
  rw [smul_smul,div_mul_eq_mul_div,mul_inv_cancel₀ hk.ne',one_div] at he
  exact he

theorem nested (ht : θ ∈ belt)
    (hs : ∀ r ∈ widths, ∃ a b, Small a b ∧ normal (Level.orbit (θ,r)) g = map a b) :
    Sleeve (fun r => normal (Level.orbit (θ,r)) g '' pattern θ r) := by
  have hh (r) (hr : r ∈ widths) :
      (∃ c : ℂ, ∃ u : ℝ, 0 < u ∧ Frames θ g r = ball c u) ∧
      ball (0:ℂ) (5/2) ⊆ Frames θ g r ∧ Frames θ g r ⊆ ball 0 4 := by
    obtain ⟨a,b,h,he⟩ := hs r hr
    unfold Frames
    rw [he]
    exact ⟨h.image (size_pattern ht hr),h.surrounds (size_pattern ht hr)⟩
  change Sleeve (Frames θ g)
  refine ⟨fun r hr => ?_,fun r hr => (hh _ hr).2.1,fun r hr => (hh _ hr).2.2,fun r hr => ?_,?_⟩
  · obtain ⟨_,_,_,he⟩ := (hh r hr).1
    rw [he]
    exact isOpen_ball
  · obtain ⟨_,_,hu,he⟩ := (hh r hr).1
    rw [he]
    exact Transverse.Circles.ball _ hu
  intro r hr s hs' hrs
  obtain ⟨c,u,_,he⟩ := (hh r hr).1
  obtain ⟨a,b,hb,hg⟩ := hs s hs'
  exact inside ht hr hs' hrs (by rw [he]; exact convex_ball _ _)
    ((hh r hr).2.1 (mem_ball_self (by norm_num))) (by rw [hg]; exact openChart hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius
end
