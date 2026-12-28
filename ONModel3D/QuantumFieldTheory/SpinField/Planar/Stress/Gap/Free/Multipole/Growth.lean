module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Growth below the fourth inverse power

The bound on values in the annulus controls all first derivatives
on the smaller annulus by comparison. This gives the third moment
condition for the Newton expansion without separate derivative data.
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
variable {b : ℝ}

structure Growth (f : Space → ℝ) (R b : ℝ) : Prop extends Punctured f R where
  nonneg : 0 ≤ b
  order : b < 4
  bound : ∃ C : ℝ, 0 < C ∧ ∀ x, 0 < ‖x‖ → ‖x‖ < R → |f x| ≤ C*‖x‖^(-b)

theorem Growth.on_annulus (h : Growth f R b) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → 4*r < R →
      ∀ y, r ≤ ‖y‖ → ‖y‖ ≤ 2*r →
        |f y| ≤ C*r^(-b) ∧ ∀ i, |slope f i y| ≤ 8*(C*r^(-b))/r := by
  obtain ⟨M,hM,hf⟩ := h.bound
  let C := M*(1/2 : ℝ)^(-b)
  have hC : 0 < C := mul_pos hM (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C,hC,fun r hr hR y hy hy' => ?_⟩
  have hpos := half_pos hr
  have hl (z : Space) (hz : dist z y ≤ r/2) : r/2 ≤ ‖z‖ ∧ ‖z‖ < 4*r := by
    rw [dist_eq_norm] at hz
    have hh := norm_le_norm_sub_add y z
    rw [norm_sub_rev] at hh
    constructor
    · linarith
    linarith [norm_le_norm_sub_add z y]
  have hbound (z : Space) (hz : dist z y ≤ r/2) : |f z| ≤ C*r^(-b) := by
    obtain ⟨hlo,hhi⟩ := hl z hz
    refine (hf z (hpos.trans_le hlo) (hhi.trans hR)).trans ?_
    unfold C
    rw [mul_assoc,← Real.mul_rpow (by norm_num) hr.le,one_div,inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hpos hlo (neg_nonpos.mpr h.nonneg)) hM.le
  refine ⟨hbound y (by simpa using hpos.le),fun i => ?_⟩
  let g := window f (r/4) (4*r)
  have hg : ContDiff ℝ 2 g := h.window (by positivity) (by linarith) hR.le
  have he (z : Space) (hz : dist z y ≤ r/2) : g =ᶠ[𝓝 z] f :=
    window_middle (by positivity) (by linarith [(hl z hz).1]) (hl z hz).2
  have hh (z : Space) (hz : dist z y < r/2) : TraceAt g z 0 := by
    have h₁ := h.harmonic z (hpos.trans_le (hl z hz.le).1) ((hl z hz.le).2.trans hR)
    have hz' := trace_laplacian hg z
    rwa [Chain.laplacian_congr (he z hz.le),h₁] at hz'
  have hb (z : Space) (hz : dist z y = r/2) : |g z| ≤ C*r^(-b) := by
    rw [(he z hz.le).eq_of_nhds]
    exact hbound z hz.le
  have h₁ := slope_bound hg (mul_pos hC (Real.rpow_pos_of_pos hr (-b))) hpos hh hb i
  rw [OrderedPhase.Newton.slope,(he y (by simpa using hpos.le)).fderiv_eq] at h₁
  exact h₁.trans_eq (by ring)

theorem Growth.source (h : Growth f R b) : Source (shell f) := by
  obtain ⟨C,hC,hf⟩ := h.on_annulus
  obtain ⟨K,hK,hb⟩ := h.shell_bound
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ 4*r < R := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < R/4 from by have := h.pos; positivity)] with r hr
    exact ⟨hr.1,by linarith [hr.2]⟩
  have ho : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, 2*r < ‖x‖ → shell f r x = 0 := by
    filter_upwards [hr] with r h x hx
    exact shell_outer f h.1 (by linarith [h.1])
  refine ⟨hr.mono (fun r h' => h.continuous h'.1 (by linarith [h'.1,h'.2])),
    hr.mono (fun _ h' => shell_compact f h'.1),ho,?_⟩
  refine moment_decay h.order (show 0 ≤ 9*K*C from by positivity) ho ?_
  filter_upwards [hr] with r h' x
  have hpr := h'.1
  refine (hb r hpr (by linarith [h'.2]) (C*r^(-b)) (8*(C*r^(-b))/r)
    (by positivity) (by positivity) (hf r hpr h'.2) x).trans_eq ?_
  field_simp
  ring

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
