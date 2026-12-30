module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Square
import Mathlib.Tactic.Linarith

/-! Transfer mean-square convergence from bounded finite restarts when
the cost in mean of restarting vanishes with its depth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint

open Filter MeasureTheory
open Recovery.Separation.Transfer (Square)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]

theorem square_of_restarts {X : ℕ → Ξ → ℝ} {Y : ℕ → ℕ → Ξ → ℝ}
    {Z : ℕ → Ξ → ℝ} {W : Ξ → ℝ} {r : ℕ → ℝ}
    (hm : ∀ n, Measurable (X n)) (hx : ∀ n ξ, |X n ξ| ≤ 1)
    (hy : ∀ k n ξ, |Y k n ξ| ≤ 1) (hl : ∀ k, Square ρ (Y k) (Z k)) (hz : Square ρ Z W)
    (hr : Tendsto r atTop (𝓝 0))
    (he : ∀ k, ∀ᶠ n in atTop, (∫ ξ, |X n ξ-Y k n ξ| ∂ρ) ≤ r k) :
    Square ρ X W := by
  have hi (n) : MemLp (X n) 2 ρ := MemLp.of_bound (hm n).aestronglyMeasurable 1
    (.of_forall fun ξ => hx n ξ)
  refine ⟨hz.fixed,hi,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have ht : 0 < ε/12 := by positivity
  obtain ⟨k,hk,hk'⟩ := ((hr.eventually_lt_const ht).and (hz.limit.eventually_lt_const ht)).exists
  filter_upwards [he k,(hl k).limit.eventually_lt_const ht] with n hn hn'
  have hxy : Integrable (fun ξ => (X n ξ-Y k n ξ)^2) ρ :=
    ((hi n).sub ((hl k).varying n)).integrable_sq
  have h₁ : Integrable (fun ξ => |X n ξ-Y k n ξ|) ρ :=
    (((hi n).sub ((hl k).varying n)).integrable one_le_two).abs
  have hb : (∫ ξ, (X n ξ-Y k n ξ)^2 ∂ρ) ≤ 2*r k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn zero_le_two)
    rw [← integral_const_mul]
    refine integral_mono hxy (h₁.const_mul _) fun ξ => ?_
    rw [← sq_abs,pow_two]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      ((add_le_add (hx n ξ) (hy k n ξ)).trans_eq one_add_one_eq_two)) (abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  refine (Recovery.Strong.Coupling.chain (hi n) ((hl k).varying n) (hz.varying k) hz.fixed).trans_lt ?_
  linarith only [hk,hk',hn',hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint
