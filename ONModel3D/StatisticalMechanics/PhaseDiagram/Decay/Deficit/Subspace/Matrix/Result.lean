module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Cauchy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Length.Coarse

/-! The arbitrary-band estimate with dimension-independent frequency gain, slow/subspace.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b B c : ℝ} {R r k f a : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {T : Finset (Fin f)} {l : Fin f → Fin M.B}

def rough (A B c : ℝ) : ℝ := 2 + 2*(loss A B c + 2) + 2*(2*A+8)

theorem loss_nonneg (hA : 10 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) : 0 ≤ loss A B c := by
  unfold loss
  have : 0 ≤ A+3 := by linarith
  positivity

theorem rough_pos (hA : 10 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) : 0 < rough A B c := by
  unfold rough
  linarith [loss_nonneg hA hB hc]

theorem rough_bound (hr : 128 ≤ r) (hA : 10 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hf : f ≤ 2*r) (ha : a ≤ 2*r) {v : ℝ} (hv : 0 ≤ v) :
    2 * (4:ℝ)^a * ((((r:ℝ)^(loss A B c + 2))^f * v)^2 *
      ((r:ℝ)^(2*A+8))^(2*a)) ≤ ((r:ℝ)^(rough A B c * r) * v)^2 := by
  have hr' : 1 ≤ r := by omega
  have hr₁ := cast_one hr'
  have hr₂ : (128:ℝ) ≤ r := by exact_mod_cast hr
  have h₀ : 2 * (4:ℝ)^a ≤ ((r:ℝ)^(2*r))^2 := by
    have h : 2 * (4:ℝ)^a ≤ 8^(2*r) := by
      rw [show (8:ℝ) = 2*4 by norm_num, mul_pow]
      exact mul_le_mul (le_self_pow₀ (by norm_num) (by omega)) (pow_le_pow_right₀
        (by norm_num) ha) (by positivity) (by positivity)
    exact (h.trans (pow_le_pow_left₀ (by norm_num) (by linarith : (8:ℝ) ≤ r) _)).trans
      (le_self_pow₀ (one_le_pow₀ hr₁) two_ne_zero)
  have ht : (r:ℝ)^(2*r) * ((r:ℝ)^(loss A B c + 2))^f * ((r:ℝ)^(2*A+8))^a ≤
      (r:ℝ)^(rough A B c * r) := by
    have hp := zero_lt_one.trans_le hr₁
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_natCast (r:ℝ) (2*r), ← Real.rpow_add hp, ← Real.rpow_add hp]
    refine exp_mono hr' ?_
    have h₁ : (a:ℝ) ≤ 2*r := by exact_mod_cast ha
    have h₂ : (f:ℝ) ≤ 2*r := by exact_mod_cast hf
    push_cast
    unfold rough
    linarith [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 2*A+8),
      mul_le_mul_of_nonneg_left h₂ (by linarith [loss_nonneg hA hB hc] :
        0 ≤ loss A B c + 2)]
  refine (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans
    (le_trans ?_ (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ht hv) 2))
  rw [mul_comm 2 a, pow_mul _ a 2]
  exact le_of_eq (by ring)

/-- Second moment bound with a gain at all frequencies, before summing their
products. It does not depend on the product dimension. -/
theorem Band.high_band (D : Band M k b T l) (P : Basis M k b)
    (h : Control i j ν M k b c B) (hc : 0 < c) (hB : 0 ≤ B)
    (hr : 1+9*b ≤ r) (hf : f ≤ 2*r) (ha : a ≤ 2*r)
    (hu : Length ν.toMeasure (P.reading (signalAt i j ν R)) r A 4) :
    energyNorm ν.toMeasure (draw ν p) (P.reading (signalAt i j ν R)) (D.table i j ν) a ≤
      (r:ℝ)^(rough A B c * r) * D.volume^c := by
  have hv := D.volume_pos
  have hrms := D.major_rms h P.bound hc hr hf
  have hop := energy_op (P.reading_bounded (signal_bound i j ν R))
    (fun y => (D.front y).bounded) D.major_bounded (D.table_bound h P.bound hc hr hf) a
  have hU := Real.sqrt_le_sqrt (hu (2*a) (by omega))
  rw [mul_comm 2 (2*a), pow_mul _ (2*a), Real.sqrt_sq (by positivity)] at hU
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp (hop.trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hrms hU (Real.sqrt_nonneg _) (sq_nonneg _))
    (by positivity)).trans ?_
  exact rough_bound M.scales.order M.scales.large hB hc hf ha (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
