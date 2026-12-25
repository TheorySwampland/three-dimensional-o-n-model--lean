module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Laplace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.ConvexKernel

/-! Functions of the inverse distance. The inverse distance is harmonic with squared
gradient its fourth power, so the Laplacian of a function of it is the second derivative
times the fourth power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open InnerProductSpace Filter
open scoped ContDiff Laplacian Topology

variable {φ : ℝ → ℝ} {a b : ℝ}

/-- The function `φ` of the inverse distance, with the value at `b` at the origin. -/
def inverse (φ : ℝ → ℝ) (b : ℝ) (x : Space) : ℝ := if x = 0 then φ b else φ ‖x‖⁻¹

/-- The Laplacian of a function of the inverse distance. -/
def wave (φ : ℝ → ℝ) (x : Space) : ℝ := deriv (deriv φ) ‖x‖⁻¹ * ‖x‖⁻¹^4

theorem inverse_of_ne {x : Space} (hx : x ≠ 0) : inverse φ b x = φ ‖x‖⁻¹ := ite_eq_right hx

theorem inverse_near (hb : 0 < b) (h : ∀ u, b ≤ u → φ u = φ b) {x : Space}
    (hx : ‖x‖ ≤ b⁻¹) : inverse φ b x = φ b := by
  by_cases h0 : x = 0
  · exact ite_eq_left h0
  · rw [inverse_of_ne h0]
    exact h _ ((le_inv_comm₀ (norm_pos_iff.mpr h0) hb).mp hx)

theorem inverse_eventually (hb : 0 < b) (h : ∀ u, b ≤ u → φ u = φ b) :
    inverse φ b =ᶠ[𝓝 0] fun _ => φ b := by
  filter_upwards [Metric.closedBall_mem_nhds (0:Space) (inv_pos.mpr hb)] with x hx
  exact inverse_near hb h (by simpa using hx)

theorem inverse_smooth (hφ : ContDiff ℝ ∞ φ) (hb : 0 < b) (h : ∀ u, b ≤ u → φ u = φ b) :
    ContDiff ℝ ∞ (inverse φ b) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases h0 : x = 0
  · subst h0
    exact contDiffAt_const.congr_of_eventuallyEq (inverse_eventually hb h)
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun x : Space => φ ‖x‖⁻¹) ?_ ?_
    · exact hφ.contDiffAt.comp x ((contDiffAt_id.norm ℝ h0).inv (norm_ne_zero_iff.mpr h0))
    · filter_upwards [isOpen_ne.mem_nhds h0] with y hy
      exact inverse_of_ne hy

theorem laplace_inverse (hφ : ContDiff ℝ ∞ φ) (hb : 0 < b) (h : ∀ u, b ≤ u → φ u = φ b) :
    Δ (inverse φ b) = wave φ := by
  funext x
  by_cases h0 : x = 0
  · subst h0
    rw [(laplacian_congr_nhds (inverse_eventually hb h)).eq_of_nhds,
      laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [wave,iteratedFDeriv_const_of_ne]
  · have h1 := Tensor.laplacian_radial_of_ne (hφ.of_le (by simp)) (y := 0) h0
    rw [sub_zero] at h1
    rw [wave,← h1]
    have he : inverse φ b =ᶠ[𝓝 x] Tensor.radial 0 φ := by
      filter_upwards [isOpen_ne.mem_nhds h0] with y hy
      rw [inverse_of_ne hy,Tensor.radial,sub_zero]
    have h2 (i : Fin 3) : Propagate.slope (inverse φ b) i =ᶠ[𝓝 x]
        QuantumFieldTheory.SpinField.OrderedPhase.Newton.slope (Tensor.radial 0 φ) i := by
      filter_upwards [he.eventuallyEq_nhds] with y hy
      exact congrArg (fun L : Space →L[ℝ] ℝ => L (Propagate.axis i)) hy.fderiv_eq
    rw [Propagate.laplace_eq (inverse_smooth hφ hb h)]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun L : Space →L[ℝ] ℝ => L (Propagate.axis i)) (h2 i).fderiv_eq

/-- A smooth profile which vanishes at both ends gives a smooth function of compact support. -/
theorem Smooth.inverse (hφ : ContDiff ℝ ∞ φ) (ha : 0 < a) (hb : 0 < b) (h0 : ∀ u ≤ a, φ u = 0)
    (h1 : ∀ u, b ≤ u → φ u = 0) : Smooth fun x => φ ‖x‖⁻¹ := by
  have he : (fun x : Space => φ ‖x‖⁻¹) = Fourth.inverse φ b := funext fun x => by
    by_cases hx : x = 0
    · subst hx
      rw [norm_zero,inv_zero,h0 0 ha.le,Fourth.inverse,ite_eq_left rfl,h1 b le_rfl]
    · rw [inverse_of_ne hx]
  refine ⟨he ▸ inverse_smooth hφ hb fun u hu => (h1 u hu).trans (h1 b le_rfl).symm,?_⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0:Space) a⁻¹) fun x hx => h0 _ ?_
  have hx : a⁻¹ < ‖x‖ := by simpa using hx
  exact inv_le_of_inv_le₀ ha hx.le

theorem laplace_inverse_compact (hφ : ContDiff ℝ ∞ φ) (ha : 0 < a) (hb : 0 < b)
    (h0 : ∀ u ≤ a, φ u = 0) (h1 : ∀ u, b ≤ u → φ u = 0) :
    (Δ fun x : Space => φ ‖x‖⁻¹) = wave φ := by
  rw [← laplace_inverse hφ hb fun u hu => (h1 u hu).trans (h1 b le_rfl).symm]
  congr 1
  funext x
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero,inv_zero,h0 0 ha.le,Fourth.inverse,ite_eq_left rfl,h1 b le_rfl]
  · rw [inverse_of_ne hx]

theorem deriv_smooth (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (deriv φ) :=
  (contDiff_infty_iff_deriv.mp hφ).2

/-- The second derivative vanishes where the profile is affine. -/
theorem second_zero_of_eventually {c d u : ℝ} (h : ∀ᶠ v in 𝓝 u, φ v = c * v + d) :
    deriv (deriv φ) u = 0 := by
  have h1 : deriv φ =ᶠ[𝓝 u] fun _ => c := by
    filter_upwards [(show φ =ᶠ[𝓝 u] fun v => c * v + d from h).eventuallyEq_nhds] with v hv
    rw [hv.deriv_eq]
    simp
  rw [h1.deriv_eq,deriv_const]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
