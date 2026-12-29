module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Visit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At all dyadic radii of one mass window, the two-charge volume
weight is bounded by a constant times its terminal value. Both
independent bridges use the same ambient volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture

open Filter
open scoped Topology InnerProductSpace

open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Length
open NonGaussian.Qualification (amplitude)

variable {β D K A η C c : ℝ} {i j N : ℕ} {z : Site} {e : Site × Site}

def weight (β : ℝ) (i : ℕ) := ((2:ℝ)^i)^3 * leg β i^2

theorem weight_pos (hb : 0 < β) (i : ℕ) : 0 < weight β i :=
  mul_pos (by positivity) (sq_pos_of_pos (leg_pos hb i))

private theorem covered (h : Meeting D) (hb : β ∈ Set.Icc (betaChi/2) betaChi)
    (hA : 0 ≤ A) (ha : Nearby D (h.L+4) A)
    (hK : h.K*A ≤ K) (hK' : h.K^2*A ≤ K)
    (hij : i+h.L ≤ j) (hw : (2:ℝ)^j * m β ≤ D) :
    weight β i ≤ (h.K*K)^2 * weight β j := by
  obtain ⟨N,⟨Z,hZ,hm⟩,hv⟩ :=
    ((h.detect β hb i j hij hw).and_eventually (visit h hb hA ha hK hK' hij hw)).exists
  have hp := h.pos
  have hi := (in_band hb).1
  have hg : 0 < g β j := free_axial_pos hi _
  have he (z : Site) :
      meanHit hi.le h.a h.A N (h.B*2^i) j z ^ 2 * leg β i^2 ≤ (K*(g β j * leg β j))^2 := by
    apply meanHit_bound _ (sq_nonneg _) (sq_nonneg _)
    intro e hmem
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (hit_nonneg _) (leg_pos hi i).le) (hv z e hmem) _
  apply le_of_mul_le_mul_left _ (show 0 < g β j^2 / ((2:ℝ)^i)^3 by positivity)
  calc
    _ = g β j^2 * leg β i^2 := by unfold weight; field_simp
    _ ≤ (h.K * ∑ z ∈ Z, meanHit hi.le h.a h.A N (h.B*2^i) j z ^ 2) * leg β i^2 :=
      mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ ≤ h.K * ((Z.card:ℝ) * (K*(g β j * leg β j))^2) := by
      rw [mul_assoc,Finset.sum_mul]
      apply mul_le_mul_of_nonneg_left _ hp.le
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ (fun z _ => he z)
    _ ≤ h.K * (h.K * ((2:ℝ)^j/2^i)^3 * (K*(g β j * leg β j))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ (sq_nonneg _)) hp.le
    _ = _ := by unfold weight; field_simp

def Comparison (D M : ℝ) : Prop :=
  ∀ (β : ℝ), β ∈ Set.Icc (betaChi/2) betaChi → ∀ i j : ℕ,
    i ≤ j → (2:ℝ)^j * m β ≤ D → weight β i ≤ M * weight β j

theorem comparison (h : Meeting D) (hs : Length.Return.Powers D η C)
    (hη : 0 < η) (hC : 0 < C) (hd : Density D c) (hc : 0 < c) :
    ∃ M : ℝ, 1 ≤ M ∧ Comparison D M := by
  obtain ⟨A,hA,ha⟩ := nearby hs hη hC hd hc (h.L+4)
  let K := max (h.K*A) (h.K^2*A)
  refine ⟨max 1 (max ((h.K*K)^2) (A^2)),le_max_left ..,fun β hb i j hij hw => ?_⟩
  have hi := (in_band hb).1
  have hm := (weight_pos hi j).le
  by_cases ht : i+h.L ≤ j
  · exact (covered h hb hA.le ha (le_max_left ..) (le_max_right ..) ht hw).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hm)
  have hh := pow_le_pow_left₀ (leg_pos hi i).le (ha β hb i j hij (by omega) hw) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_max_right ..)) hm)
  unfold weight
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two hij) _)
    hh (sq_nonneg _) (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture
end
