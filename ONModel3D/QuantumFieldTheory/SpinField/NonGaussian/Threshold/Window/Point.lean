module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Region.Definition

/-! Uniform point bounds on the inner shell in ratio/arm.md (3)–(4).
The inner scale need not have a positive dyadic increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (exists_dist_eq_coord)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {u v : ℕ} {x z : Site}

theorem twoPoint_neg (hν : IsFreeBoundaryState β ν) (x : Site) :
    twoPoint ν (-x) = twoPoint ν x := spinTwoPoint_neg (state_of_free hν).stationary x

private theorem coord_norm (x : Site) : ∃ i, ‖x‖ = ((x i).natAbs : ℝ) := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord x 0
  rw [dist_zero_right,Pi.zero_apply,Int.cast_zero,sub_zero,← Int.cast_abs,
    Int.abs_eq_natAbs,Int.cast_natCast] at hi
  exact ⟨i,hi⟩

theorem twoPoint_le_axial_of_norm (hν : IsFreeBoundaryState β ν)
    (hx : (v : ℝ) ≤ ‖x‖) : twoPoint ν x ≤ axial ν v := by
  obtain ⟨i,hi⟩ := coord_norm x
  rw [hi] at hx
  exact (twoPoint_le_axial hν x i).trans (axial_antitone hν (Nat.cast_le.mp hx))

theorem twoPoint_le_density (hν : IsFreeBoundaryState β ν)
    {M : ℕ} (hv : 0 < v) (hM : 0 < M) (hx : (v : ℝ) ≤ M * ‖x‖) :
    twoPoint ν x ≤ pointDecayConstant * (M : ℝ)^3 * boxDensity ν v := by
  obtain ⟨i,hi⟩ := coord_norm x
  rw [hi] at hx
  have h : v ≤ M * (x i).natAbs := by exact_mod_cast hx
  let r := min v (x i).natAbs
  have hr : v ≤ M * r := by
    unfold r
    rcases le_total v (x i).natAbs with hle | hle
    · rw [min_eq_left hle]
      exact Nat.le_mul_of_pos_left _ hM
    · rwa [min_eq_right hle]
  have hp : 0 < r := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hr
    exact hv.not_ge hr
  refine (twoPoint_le_axial hν x i).trans ((axial_antitone hν (min_le_right v _)).trans ?_)
  exact axial_upper_of_le_mul hν hp (min_le_left _ _) hr

namespace Window

def pointFactor : ℝ := pointDecayConstant * 8^3

theorem pointFactor_pos : 0 < pointFactor := mul_pos pointDecayConstant_pos (by positivity)

theorem shell_point (hν : IsFreeBoundaryState β ν)
    (hu : 0 < u) (hz : (u : ℝ) / 8 ≤ ‖z‖) :
    twoPoint ν z ≤ pointFactor * boxDensity ν u := by
  have h := twoPoint_le_density hν hu (by decide : 0 < 8) (x := z)
    (by push_cast; linarith only [hz])
  simpa only [Nat.cast_ofNat,pointFactor] using h

theorem shell_natAbs (hz : ‖z‖ ≤ (u : ℝ) / 4) :
    (∑ i, (z i).natAbs) ≤ u := by
  have h (i : Fin 3) : ((z i).natAbs : ℝ) ≤ (u : ℝ) / 4 := by
    have hi := (norm_le_pi_norm z i).trans hz
    rwa [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at hi
  have ht := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin 3))
    (fun i => ((z i).natAbs : ℝ)) _ (fun i _ => h i)
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.cast_sum] at ht
  apply Nat.cast_le (α := ℝ) |>.mp
  refine ht.trans ?_
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) u]

theorem card_upper {S : Finset Site} (hu : 0 < u) (hs : ∀ z ∈ S, ‖z‖ ≤ (u : ℝ) / 4) :
    (S.card : ℝ) ≤ 27 * (u : ℝ)^3 := by
  have hsub : S ⊆ box u := fun z hz =>
    Critical.mem_box_norm.mpr ((hs z hz).trans (by linarith [Nat.cast_nonneg (α := ℝ) u]))
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  rw [Pressure.box_card]
  push_cast
  have hm : (1 : ℝ) ≤ u := by exact_mod_cast hu
  exact (pow_le_pow_left₀ (by positivity) (show 2 * (u : ℝ) + 1 ≤ 3 * u by linarith) 3).trans_eq
    (by ring)

end Window
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
end
