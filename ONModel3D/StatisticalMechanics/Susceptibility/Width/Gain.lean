module

public import ONModel3D.StatisticalMechanics.Susceptibility.Width.Sign
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Restoring one component of a ferromagnetic bond converts the second
moment of its spin product into a lower bound for its first moment. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width

open LeeYang

theorem restore {s u : ℝ} (hu : 0 ≤ u) (hs : s ≤ 1) :
    u * Real.exp (-u) * s ^ 2 ≤ s - s * Real.exp (-(u*s)) := by
  rcases le_total 0 s with hp | hn
  · have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u*s))
      (Real.exp_pos (-(u*s))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    have h2 : Real.exp (-u) ≤ Real.exp (-(u*s)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right hu hs))
    have h3 := mul_le_mul_of_nonneg_left h1 hp
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hu (sq_nonneg s))
    linarith only [h3, h4]
  · have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(u*s))) (neg_nonneg.mpr hn)
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hu (sq_nonneg s))
    linarith only [h2, h3]

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

theorem gain (f : V → ℝ) (d : E) :
    A.J d * Real.exp (-(A.J d)) * mean (A.action f) (fun σ => edge A d σ ^ 2) ≤
      A.T f (A.u d) (A.v d) := by
  let X := edge A d
  let Y (σ : V → Spin N) := X σ * Real.exp (-(A.J d * X σ))
  let c := A.J d * Real.exp (-(A.J d))
  have hx : Continuous X := continuous_edge A d
  have hy : Continuous Y := hx.mul ((hx.const_mul _).neg.rexp)
  have ha := Probe.continuous_action A f
  have ht := LayerBridge.Capacity.mean_mono
    (F := fun σ => c * X σ ^ 2) (G := fun σ => X σ - Y σ) ha
    (continuous_const.mul (hx.pow 2)) (hx.sub hy) (fun σ => restore (A.ferro _) (edge_le _ _ σ))
  rw [LayerBridge.Capacity.mean_const_mul, LayerBridge.Capacity.mean_sub _ hx hy ha] at ht
  exact ht.trans (sub_le_self _ (dropped_nonneg A f d))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width
