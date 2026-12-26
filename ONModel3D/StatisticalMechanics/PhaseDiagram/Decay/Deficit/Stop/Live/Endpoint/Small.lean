module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Face

/-! Making every raw gain small compared with the size of a face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open MeasureTheory Finset Filter Ladder Report Endpoint


variable {K m R k : ℕ} {s w : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Protocol ↥(slab s w R) K} {q : ↥(slab s w R) → Ω → ℝ}
    {step : ↥(slab s w R) × Fin m ≃ Fin K} {Y τ γ c C : ℝ}

def length (R : ℕ) : ℕ := (2*R+1)^3 + 1

def gain (R : ℕ) : ℝ := 1 / (2 * (length R:ℝ))

theorem length_pos (R : ℕ) : 0 < (length R:ℝ) := by unfold length; positivity

theorem gain_pos (R : ℕ) : 0 < gain R := by unfold gain; have := length_pos R; positivity

theorem length_gain (R : ℕ) : (length R:ℝ) * gain R = 1/2 := by
  have := length_pos R
  unfold gain
  field_simp

theorem gain_le (R : ℕ) : gain R ≤ 1/2 :=
  (le_mul_of_one_le_left (gain_pos _).le (show 1 ≤ (length R:ℝ) by
    exact_mod_cast Nat.succ_pos _)).trans_eq (length_gain _)

def Small (R : ℕ) (Y : ℝ) (m : ℕ) : Prop := 1 / (Y*m) ≤ gain R ^ 2

theorem eventually_small (R : ℕ) (_ : 0 < Y) : ∀ᶠ m : ℕ in atTop, Small R Y m := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul Y⁻¹
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const (pow_pos (gain_pos R) 2)] with m hm
  simpa only [Small,one_div,mul_inv] using hm

theorem Small.bound (hm : Small R Y m) (hY : 0 < Y) (hτ : τ ≤ 1)
    (h : Faces P q μ step R Y τ γ c C) (i : Fin K) (ξ : Record K) :
    P.gain i ξ ≤ gain R :=
  le_of_sq_le_sq ((h.gain i ξ).trans ((div_le_div_of_nonneg_right hτ
    (mul_nonneg hY.le (Nat.cast_nonneg _))).trans hm)) (gain_pos R).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end
