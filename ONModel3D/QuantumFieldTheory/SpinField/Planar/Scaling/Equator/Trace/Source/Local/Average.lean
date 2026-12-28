module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Displacement

/-! Smoothing the sensor on a lattice cube preserves the signed
calibration term. Only a one-cell modulus of the magnetic test
enters the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Probe

open Critical NonGaussian MeasureTheory Stress.Fixed
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete.Change (smooth radius)
open Construction.Displacement (step)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw}
    {r s l : ℕ} {C D K : ℝ}

theorem average_bound (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C)
    (hV : Construction.Mesh.Local ν (smooth l U) s D) (P : Probe)
    (hk : ∀ i, modulus ν P (step i) ≤ K) :
    |evaluate hV P - evaluate hU P| ≤ 3 * l * (C * K) := by
  let b := ((box l).card : ℝ)
  have hb : 0 < b := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, by simp [mem_box_norm]⟩)
  have he : evaluate hV P - evaluate hU P =
      b⁻¹ * ∑ u ∈ box l, (evaluate hU (shift P u) - evaluate hU P) := by
    rw [evaluate_average hν hU hV (l := l) (fun _ _ _ => rfl), Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hb.ne']
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr hb)]
  have hp := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := box l) fun u hu => displacement hν hU P hk hu)
  rw [Finset.sum_const, nsmul_eq_mul] at hp
  exact (mul_le_mul_of_nonneg_left hp (inv_pos.mpr hb).le).trans_eq (inv_mul_cancel_left₀ hb.ne' _)

theorem mesh_bound {n : ℕ} {h : ℕ → ℝ} {L : ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C)
    (hV : Construction.Mesh.Local ν (smooth (radius h n) U) s D)
    (hn : 0 < (n : ℝ)) (hh : 0 < h n) (hK : 0 ≤ K)
    (hC : C ≤ L * (((n : ℝ) * h n)⁻¹) ^ 3) (P : Probe)
    (hk : ∀ i, modulus ν P (step i) ≤ K * n) :
    |evaluate hV P - evaluate hU P| ≤ 3 * L * K * (h n) ^ 5 / n := by
  have hpos := (Real.sqrt_nonneg _).trans (hU.state 0 0).2
  have hr : (radius h n : ℝ) ≤ n * h n ^ 8 := Nat.floor_le (by positivity)
  refine (average_bound hν hU hV P hk).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ K * n))
    (by positivity) (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Probe
end
