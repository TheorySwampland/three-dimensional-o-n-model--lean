module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Second
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Slope

/-! Comparison of the quadratic terms at equality in the real-field bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

theorem second_le {m a b m' a' b' : ℝ → ℝ} {x y z : ℝ}
    (hd : ∀ t, HasDerivAt m (m' t) t) (he : ∀ t, HasDerivAt a (a' t) t)
    (hf : ∀ t, HasDerivAt b (b' t) t) (hx : HasDerivAt m' x 0) (hy : HasDerivAt a' y 0)
    (hz : HasDerivAt b' z 0) (hm : 0 < m 0) (ha : a 0 = 0) (hb : b 0 = 0)
    (hle : ∀ t, m t * b t ≤ a t ^ 2) :
    m 0 * z ≤ 2 * a' 0 ^ 2 := by
  let g (t : ℝ) := (1:ℝ) + (a t * a t - m t * b t)
  let d (t : ℝ) := a' t * a t + a t * a' t - (m' t * b t + m t * b' t)
  have h₁ (t) : HasDerivAt g (d t) t := (((he t).fun_mul (he t)).sub
    ((hd t).fun_mul (hf t))).const_add _
  have h₂ := ((hy.fun_mul (he 0)).add ((he 0).fun_mul hy)).sub
    ((hx.fun_mul (hf 0)).add ((hd 0).fun_mul hz))
  have h₀ : g 0 = 1 := by simp [g,ha,hb]
  have hp (t) : 1 ≤ g t := le_add_of_nonneg_right (sub_nonneg.mpr (by simpa [sq] using hle t))
  have hmin : IsLocalMin g 0 := Filter.Eventually.of_forall fun t => h₀.trans_le (hp t)
  have h3 := hmin.hasDerivAt_eq_zero (h₁ 0)
  have h4 : b' 0 = 0 := by
    simpa [d,ha,hb,hm.ne'] using h3
  have h5 := Large.Plane.second_nonneg h₁ h₂ h₀ h3 hp
  rw [ha,hb,h4] at h5
  linarith only [h5]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
