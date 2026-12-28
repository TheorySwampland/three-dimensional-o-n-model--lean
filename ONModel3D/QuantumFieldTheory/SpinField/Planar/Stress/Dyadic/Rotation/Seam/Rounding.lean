module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Deletion
public import Mathlib.Analysis.Complex.Schwarz

/-! # Uniform rounding from the full complex coordinate ball -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Real Set Metric

variable {N R C : ℝ} {n : ℕ} {μ : ℝ} {ι : Type} [Fintype ι]
    {X : ι → ℝ} {Y : (ι → ℤ) → ℂ} {g : (ι → ℂ) → ℂ}

theorem rounded_coordinate (hR : 0 < R) {x : ℝ} {p : ℤ}
    (hp : |(p:ℝ)-R*x| ≤ 1/2) : |(p:ℝ)/R-x| ≤ 1/2/R := by
  rw [show (p:ℝ)/R-x = ((p:ℝ)-R*x)/R by field_simp, abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right hp hR.le

/-- The full coordinate polydisk is the ball for the sup norm. Schwarz
therefore gives a single rounding cost independent of the dimension. -/
theorem Sampled.round (h : Sampled N R X Y g C n μ) (hs : SampleReady C N R)
    (p : ι → ℤ) (hp : ∀ i, |(p i:ℝ)-R*X i| ≤ 1/2) :
    ‖g (fun i => (X i:ℂ)) - Y p‖ ≤ exp (-(3*N^9)) := by
  let c : ι → ℂ := fun i => (X i:ℂ)
  let z : ι → ℂ := fun i => (p i:ℂ) / R
  have hR := hs.rpos
  have hp' (i) := rounded_coordinate hR (hp i)
  have hz : dist z c ≤ (1/2:ℝ)/R := by
    rw [dist_eq_norm_sub]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)/R)).mpr
    intro i
    rw [Pi.sub_apply]
    change ‖(p i:ℂ)/R - (X i:ℂ)‖ ≤ _
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact hp' i
  have hc : ‖g c‖ ≤ exp (C*N^17) := h.bound c fun _ => by simp only [c,sub_self,norm_zero]; positivity
  have hm : MapsTo g (ball c (R^(-(1/5:ℝ)))) (closedBall (g c) (2*exp (C*N^17))) := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm_sub, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (h.bound u ?_) hc)
    have hdist := (mem_ball.mp hu).le
    rw [dist_eq_norm_sub, pi_norm_le_iff_of_nonneg (by positivity)] at hdist
    exact hdist
  have hd := Complex.dist_le_div_mul_dist_of_mapsTo_ball h.holo.differentiableOn hm
    (mem_ball.mpr (hz.trans_lt hs.short))
  have hv : ‖g c-g z‖ ≤ exp (-(3*N^9))/2 := by
    rw [norm_sub_rev, ← dist_eq_norm_sub]
    exact hd.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans hs.variation)
  have he := (h.grid p (fun i => (hp' i).trans hs.short.le)).trans
    (hs.grid_bound h.order h.mu_pos h.mu_le)
  have hg : ‖g z-Y p‖ ≤ exp (-(3*N^9))/2 :=
    he.trans (div_le_div_of_nonneg_right hs.small_grid (by norm_num))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g z) _).trans
    ((add_le_add hv hg).trans_eq (add_halves _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
