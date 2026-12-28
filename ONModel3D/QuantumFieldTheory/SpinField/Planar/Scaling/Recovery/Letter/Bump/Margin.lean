module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Difference

/-! A common transition width on the fixed grid suffices at
all sufficiently small microscopic spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump

open MeasureTheory Filter Metric
open scoped Topology

def factor (R : ℝ) := (Real.sqrt ((2*R)^3))⁻¹

theorem factor_pos {R : ℝ} (h : 0 < R) : 0 < factor R := by unfold factor; positivity

theorem margin {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ 3*t < R ∧ ∀ x y : ℝ, (2*(R-3*t))^3 ≤ y → y ≤ x →
      x ≤ (2*(R+2*t))^3 → discrepancy (factor R) x y ≤ ε := by
  let v := (2*R)^3
  let g (p : ℝ × ℝ) := discrepancy (factor R) p.1 p.2
  have hc : Continuous g := by
    exact (continuous_const.sub (continuous_const.mul continuous_fst.sqrt)).abs.add
      (continuous_const.mul (continuous_fst.sub continuous_snd).sqrt)
  have hz : g (v,v) = 0 := by
    have hp : 0 < Real.sqrt ((2*R)^3) := by positivity
    simp only [g,discrepancy,factor,v,inv_mul_cancel₀ hp.ne',sub_self,abs_zero,
      Real.sqrt_zero,mul_zero,add_zero]
  obtain ⟨d,hd,hg⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := (v,v))) ε hε
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha : Tendsto (fun t : ℝ => (2*(R-3*t))^3) (𝓝[>] 0) (𝓝 v) := by
    simpa only [v,mul_zero,sub_zero] using (((tendsto_const_nhds (x := R)).sub
      (h₀.const_mul 3)).const_mul 2).pow 3
  have hb : Tendsto (fun t : ℝ => (2*(R+2*t))^3) (𝓝[>] 0) (𝓝 v) := by
    simpa only [v,mul_zero,add_zero] using (((tendsto_const_nhds (x := R)).add
      (h₀.const_mul 2)).const_mul 2).pow 3
  have ht₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hr,hl,hu⟩ := (ht₀.and
    ((h₀.eventually_lt_const (by positivity : (0 : ℝ) < R / 3)).and
      ((ha.eventually_const_lt (sub_lt_self v hd)).and
        (hb.eventually_lt_const (lt_add_of_pos_right v hd))))).exists
  refine ⟨t,ht,by linarith only [hr],fun x y hy hxy hx => ?_⟩
  have h := hg (x := (x,y)) (by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
    dsimp only
    constructor <;> constructor <;> linarith only [hl,hu,hx,hy,hxy])
  rw [hz,dist_zero_right,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump
end
