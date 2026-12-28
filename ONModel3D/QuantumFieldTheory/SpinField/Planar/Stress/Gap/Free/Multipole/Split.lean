module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Annulus
import Mathlib.Tactic.Ring

/-!
# The inner and outer charges of a punctured harmonic function

Both charges are continuous on the entire space and vanish off their
respective annuli. Taking a second, smaller cutoff permits the use of
the global product and Laplacian identities at a nonzero point.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

open MeasureTheory Metric
open StatisticalMechanics.PhaseDiagram.Decay
open OrderedPhase.Newton (laplacian slope continuous_laplacian compact_laplacian)

variable {f : Space → ℝ} {R r s : ℝ} {x y : Space}

theorem shell_eq (f : Space → ℝ) (r : ℝ) (hs : 0 < s) (hx : 3/2*s < ‖x‖) :
    shell f r x = laplacian (Multipole.window f s r) x := by
  have hn : x ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [shell,ite_eq_right hn]
  apply Chain.laplacian_congr
  filter_upwards [cap_far hs hx] with z hz
  rw [window,hz,sub_zero]

theorem Punctured.continuous (h : Punctured f R) (hr : 0 < r) (hR : r ≤ R) :
    Continuous (shell f r) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_or_ge ‖x‖ r with hx|hx
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact (h.inner hr hR hy).symm
  have he := continuous_laplacian (h.window (half_pos hr) (half_le_self hr.le) hR)
  refine he.continuousAt.congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (show 3/2*(r/2) < ‖x‖ by linarith)] with y hy
  exact (shell_eq f r (half_pos hr) hy).symm

theorem Punctured.split (h : Punctured f R) (hr : 0 < r) (hR : r ≤ R) (x : Space) :
    laplacian (Multipole.window f r R) x = shell f R x - shell f r x := by
  by_cases hx : x = 0
  · subst x
    rw [Chain.laplacian_congr (window_inner hr hR (by simpa using hr : ‖(0:Space)‖ < r)),
      Chain.laplacian_const]
    simp [shell]
  let s := min r ‖x‖ / 2
  have hs : 0 < s := half_pos (lt_min hr (norm_pos_iff.mpr hx))
  have hsr : s ≤ r := (half_le_self (lt_min hr (norm_pos_iff.mpr hx)).le).trans (min_le_left _ _)
  have hsx : 3/2*s < ‖x‖ := by
    unfold s
    linarith [min_le_right r ‖x‖,norm_pos_iff.mpr hx]
  have he : Multipole.window f r R = fun t => Multipole.window f s R t + (-1 : ℝ) * Multipole.window f s r t := by
    funext t
    simp only [Multipole.window]
    ring
  rw [he,Tensor.laplacian_add_mul (h.window hs (hsr.trans hR) le_rfl) (h.window hs hsr hR),
    shell_eq f R hs hsx,shell_eq f r hs hsx,neg_one_mul,sub_eq_add_neg]

theorem Punctured.shell_bound (h : Punctured f R) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → 2*r < R →
      ∀ (B D : ℝ), 0 ≤ B → 0 ≤ D →
      (∀ x, r ≤ ‖x‖ → ‖x‖ ≤ 2*r → |f x| ≤ B ∧ ∀ i, |slope f i x| ≤ D) →
      ∀ x, |shell f r x| ≤ K * (B/r^2 + D/r) := by
  obtain ⟨K,hK,hs⟩ := Chain.exists_shell_bound
  refine ⟨K,hK,fun r hr hR B D hB hD hu x => ?_⟩
  have hrR : r ≤ R := by linarith
  by_cases hx : ‖x‖ < r
  · rw [h.inner hr hrR hx,abs_zero]
    positivity
  by_cases hx' : 3/2*r < ‖x‖
  · rw [shell_outer f hr hx',abs_zero]
    positivity
  let b := Multipole.window f (r/2) R
  have hb := h.window (half_pos hr) ((half_le_self hr.le).trans hrR) le_rfl
  have he : b =ᶠ[𝓝 x] f := window_middle (half_pos hr) (by linarith) (by linarith)
  have hn : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hf := h.harmonic x (norm_pos_iff.mpr hn) (by linarith)
  have hz : laplacian b x = 0 := (Chain.laplacian_congr he).trans hf
  have hh := hu x (not_lt.mp hx) (by linarith)
  have heq : shell f r x = laplacian (fun z => Chain.cap r (z-0) * b z) x := by
    rw [shell,ite_eq_right hn]
    refine Chain.laplacian_congr ?_
    filter_upwards [he] with z he'
    simp only [he',sub_zero]
  rw [heq]
  refine hs r 0 b x B D hr hb hz ?_ ?_
  · rw [he.eq_of_nhds]
    exact hh.1
  intro i
  rw [OrderedPhase.Newton.slope,he.fderiv_eq]
  exact hh.2 i

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
