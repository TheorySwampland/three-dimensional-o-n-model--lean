module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Power

/-! Interpolating the scalar estimate with the arbitrary-band bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

variable {r a f : ℕ} {x v u c H q δ : ℝ}

/-- The scalar estimate pays a small power of the inverse volume up to
a selectable cutoff. -/
theorem small_cost (hr : 1 ≤ r) (hv : 0 < v) (hδ : 0 < δ)
    (hq : q*δ ≤ 0.0003) (h : v^(-(3:ℝ)) ≤ (r:ℝ)^(q*r))
    (hx : x ≤ (r:ℝ)^score r a f u 0.0001) :
    x ≤ (r:ℝ)^score r a f u 0.0002 * v^δ := by
  have h₁ := Real.rpow_le_rpow (Real.rpow_nonneg hv.le _) h (by positivity : 0 ≤ δ/3)
  rw [← Real.rpow_mul hv.le, ← Real.rpow_mul (Nat.cast_nonneg _),
    show -(3:ℝ) * (δ/3) = -δ by ring, Real.rpow_neg hv.le] at h₁
  rw [← div_le_iff₀ (by positivity : 0 < v^δ), div_eq_mul_inv]
  refine exp_mul hr hx h₁ (by positivity) ?_
  unfold score
  linarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) r)]

/-- Above the cutoff the frequency gain can pay the entire coarse cost. -/
theorem large_cost (hr : 1 ≤ r) (hv : 0 < v) (hv' : v ≤ 1) (hc : 0 < c)
    (hδ : δ ≤ c/2) (hu : 0 ≤ u) (hq : q*c = 6*H)
    (h : (r:ℝ)^(q*r) ≤ v^(-(3:ℝ))) (hx : x ≤ (r:ℝ)^(H*r) * v^c) :
    x ≤ (r:ℝ)^score r a f u 0.0002 * v^δ := by
  have h₁ := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h
    (by positivity : 0 ≤ c/6)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul hv.le,
    show q*r*(c/6) = H*r by linarith [congrArg (fun y : ℝ => y*r) hq]] at h₁
  have hs : 1 ≤ (r:ℝ)^score r a f u 0.0002 :=
    Real.one_le_rpow (cast_one hr) (by unfold score; positivity)
  refine hx.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
    (le_trans ?_ (le_mul_of_one_le_left (by positivity) hs)))
  rw [← Real.rpow_add hv]
  exact Real.rpow_le_rpow_of_exponent_ge hv hv' (by linarith)

theorem balance (hc : 0 < c) (hH : 0 < H) :
    ∃ q > (0:ℝ), ∃ δ > (0:ℝ), ∀ {r a f : ℕ} {x v u : ℝ}, 1 ≤ r → 0 < v → v ≤ 1 →
      0 ≤ u → x ≤ (r:ℝ)^(H*r) * v^c →
      (v^(-(3:ℝ)) ≤ (r:ℝ)^(q*r) → x ≤ (r:ℝ)^score r a f u 0.0001) →
      x ≤ (r:ℝ)^score r a f u 0.0002 * v^δ := by
  let q := 6*H/c
  have hq : 0 < q := by unfold q; positivity
  let δ := min (c/2) (0.0003/q)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨q, hq, δ, hδ, fun {r a f x v u} hr hv hv' hu hh hl => ?_⟩
  rcases le_total (v^(-(3:ℝ))) ((r:ℝ)^(q*r)) with h | h
  · exact small_cost hr hv hδ ((le_div_iff₀' hq).mp (min_le_right _ _)) h (hl h)
  · exact large_cost hr hv hv' hc (min_le_left _ _) hu (div_mul_cancel₀ _ hc.ne') h hh

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
