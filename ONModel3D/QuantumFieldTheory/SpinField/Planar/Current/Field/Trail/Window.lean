module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Same

/-! The window can be projected to a torus with arbitrary multiplicities.
The interpolation between the first and fourth moments is performed
before the infinite-volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian Threshold StatisticalMechanics
open Susceptibility.Average PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (gap)
open scoped Topology

variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

def duration (F : Finset I) (p : I → V) := ∑ i ∈ F, time (p i)

omit [DecidableEq V] [Fintype V] in
theorem duration_nonneg (F : Finset I) (p : I → V) : 0 ≤ duration F p :=
  Finset.sum_nonneg fun _ _ => time_nonneg _

theorem duration_first (F : Finset I) (p : I → V) :
    expectation R (duration F p) = ∑ i ∈ F, 2 * R.moment (p i) 2 := by
  simp only [duration,map_sum,first]

theorem duration_second (F : Finset I) (p : I → V) :
    expectation R (duration F p ^ 2) =
      ∑ i ∈ F, ∑ j ∈ F, expectation R (time (p i) * time (p j)) := by
  simp only [duration,sq,Finset.sum_mul,Finset.mul_sum,map_sum]
  rw [Finset.sum_comm]

theorem interpolate (F : Finset I) (p : I → V) {t : ℝ} (ht : 0 < t) :
    expectation R (duration F p ^ 2) ≤
      t * expectation R (duration F p) + expectation R (duration F p ^ 4) / t ^ 2 := by
  let D := duration F p
  have he : D ^ 2 ≤ t • D + (t^2)⁻¹ • D ^ 4 := by
    intro q
    change (D ^ 2) q ≤ (t • D + (t^2)⁻¹ • D ^ 4) q
    simp only [ContinuousMap.pow_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    have hq : 0 ≤ D q := duration_nonneg F p q
    rcases le_total (D q) t with h|h
    · exact le_add_of_le_of_nonneg (by rw [sq]; exact mul_le_mul_of_nonneg_right h hq)
        (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [le_inv_mul_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le h 2) (sq_nonneg _)).trans_eq
        (by ring)
  have hl := expectation_mono R he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,inv_mul_eq_div] at hl
  exact hl

variable {L : Side} {h k t : ℝ}

theorem periodic_zero (hh : 0 ≤ h) (hk : 0 ≤ k) (x y : Cube L) :
    neutral (erase (rotor L hh)) x y ≤ neutral (rotor L hk) x y := by
  unfold neutral Rotor.read
  rw [XY.fourier_eq,XY.fourier_eq]
  refine XY.comparison _ (erase (rotor L hh)).rate_nonneg ?_ _ _ _
  intro e
  cases e
  · exact le_rfl
  · exact hk

theorem periodic_window (hh : 0 ≤ h) (hk : 0 ≤ k) (ht : 0 < t)
    (F : Finset Site) (L : Side) :
    (∑ x ∈ F, ∑ y ∈ F, neutral (rotor L hh) (project L (x-y)) 0) ≤
      (∑ x ∈ F, ∑ y ∈ F, neutral (rotor L hk) (project L (x-y)) 0) +
      (t * (F.card * (2 * gap (N := 2) betaChi (project L) 0 1 h)) +
        expectation (rotor L hh) (duration F (project L) ^ 4) / t ^ 2) +
      (F.card:ℝ)^2 * gap (N := 2) betaChi (project L) 0 1 h ^ 2 := by
  have he := interpolate (rotor L hh) F (project L) ht
  rw [duration_first,duration_second] at he
  simp only [periodic_moment,Finset.sum_const,nsmul_eq_mul] at he
  refine le_trans ?_ (add_le_add (add_le_add le_rfl he) le_rfl)
  have hq : (F.card:ℝ)^2 * gap (N := 2) betaChi (project L) 0 1 h ^ 2 =
      ∑ _x ∈ F, ∑ _y ∈ F, gap (N := 2) betaChi (project L) 0 1 h ^ 2 := by
    simp only [Finset.sum_const,nsmul_eq_mul,sq,mul_assoc]
  rw [hq]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [map_sub,← periodic_neutral,← periodic_neutral]
  have hl := neutral_comparison (rotor L hh) (project L x) (project L y)
  rw [periodic_moment,periodic_moment,← sq] at hl
  exact hl.trans (add_le_add (add_le_add (periodic_zero hh hk _ _) le_rfl) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
