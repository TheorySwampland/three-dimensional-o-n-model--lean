module

public import UniqueCFT.Analysis.Modular.Inclusion.Maximum
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Compact spectral probes of a Lorentz strip may be removed in the
Hilbert norm. Uniform estimates are needed only on the two edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open Complex Filter UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Real Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v w : ℝ → H} {C : ℝ} {x y : H} {F G : ℂ → ℂ}

structure Sample (v w : ℝ → H) (x : H) (F : ℂ → ℂ) : Prop where
  hol : Differentiable ℂ F
  bound : ∃ B, ∀ z ∈ Borchers.strip, ‖F z‖ ≤ B
  lower : ∀ t : ℝ, F t = ⟪x,v t⟫_ℂ
  upper : ∀ t : ℝ, F (t + π * I) = ⟪x,w t⟫_ℂ

theorem Sample.boundary (h : Sample v w x F) (hv : ∀ t, ‖v t‖ ≤ C)
    (hw : ∀ t, ‖w t‖ ≤ C) {z : ℂ} (hz : z ∈ Borchers.strip) : ‖F z‖ ≤ ‖x‖ * C := by
  refine strip_bound h.hol h.bound ?_ ?_ hz
  · intro t
    rw [h.lower]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hv t) (norm_nonneg _))
  · intro t
    rw [h.upper]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hw t) (norm_nonneg _))

theorem Sample.sub (h : Sample v w x F) (g : Sample v w y G) :
    Sample v w (x-y) (fun z => F z - G z) := by
  obtain ⟨A,hA⟩ := h.bound
  obtain ⟨B,hB⟩ := g.bound
  exact ⟨h.hol.sub g.hol, ⟨A+B,fun z hz =>
    (norm_sub_le _ _).trans (add_le_add (hA z hz) (hB z hz))⟩,
    fun t => by rw [h.lower,g.lower,inner_sub_left],
    fun t => by rw [h.upper,g.upper,inner_sub_left]⟩

theorem limit {X : ℕ → H} {A : ℕ → ℂ → ℂ}
    (h : ∀ n, Sample v w (X n) (A n)) (hv : ∀ t, ‖v t‖ ≤ C)
    (hw : ∀ t, ‖w t‖ ≤ C) (hx : Tendsto X atTop (𝓝 x)) :
    ∃ f : ℂ → ℂ, TendstoUniformlyOn A f atTop Borchers.strip := by
  have hc : UniformCauchySeqOn A atTop Borchers.strip := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have he : Tendsto (fun n => ‖X n - x‖ * C) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hx).mul_const C
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he.eventually_lt_const (half_pos hε))
    refine ⟨N,fun m hm n hn z hz => ?_⟩
    rw [dist_eq_norm]
    have hn' : ‖x - X n‖ * C < ε / 2 := by rw [norm_sub_rev]; exact hN n hn
    exact (((h m).sub (h n)).boundary hv hw hz).trans_lt
      ((mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ x _)
        ((norm_nonneg _).trans (hv 0))).trans_lt (by
          rw [add_mul]
          exact (add_lt_add (hN m hm) hn').trans_eq (add_halves _)))
  exact ⟨fun z => limUnder atTop (fun n => A n z),
    hc.tendstoUniformlyOn_of_tendsto fun _ hz =>
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq hz))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
end
