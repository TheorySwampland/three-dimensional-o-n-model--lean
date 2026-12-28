module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.History

/-! Finite products of moving spectral factors along a converging
infrared row. Only fixed dyadic displacements are used even when the
number of steps back to the original dipole diverges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter NonGaussian.Long.Range
open scoped Topology

/-- Ir4 (1) along a selected row. -/
def Profile (d : ℝ → ℝ) (u : ℕ → ℝ) (e : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun i => d (t * u i)) atTop (𝓝 e)

/-- Multiplier of the exactly centered inner probe on the moving row. -/
def normalizer (α : ℝ) (d : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  weight d r k / history α d m r k

variable {α r e : ℝ} {d : ℝ → ℝ} {u : ℕ → ℝ} {m : ℝ → ℝ → ℝ} {k : ℕ → ℕ}

theorem weight_add (d : ℝ → ℝ) (r : ℝ) (j l : ℕ) :
    weight d r (j+l) = weight d (2^j * r) l * weight d r j := by
  induction l with
  | zero => simp [weight]
  | succ l ih =>
    rw [← Nat.add_assoc, weight, ih, weight, mul_assoc, Nat.add_comm j l,
      pow_add, mul_assoc]

theorem Profile.scale (h : Profile d u e) {a : ℝ} (ha : 0 < a) :
    Profile d (fun i => a * u i) e := by
  intro t ht
  simpa only [mul_assoc] using h (t*a) (mul_pos ht ha)

theorem Profile.current (h : Profile d u e) :
    Tendsto (fun i => d (u i)) atTop (𝓝 e) := by
  simpa only [one_mul] using h 1 zero_lt_one

/-- Only a fixed number of factors are multiplied before taking the limit. -/
theorem Profile.weight_limit (h : Profile d u e) (j : ℕ) :
    Tendsto (fun i => weight d (u i) j) atTop (𝓝 (((2 : ℝ)^j)^e)) := by
  induction j with
  | zero => simp only [weight, pow_zero, Real.one_rpow]; exact tendsto_const_nhds
  | succ j ih =>
    simp only [weight, pow_succ' (2 : ℝ) j, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
      (by positivity : (0:ℝ) ≤ 2^j)]
    exact (tendsto_const_nhds.rpow (h (2^j) (by positivity)) (.inl two_ne_zero)).mul ih

/-- Bound the normalized reading a fixed number of walls back by precisely
the intervening spectral factors times the inverse historical discount. -/
theorem normalizer_wall_le {j l : ℕ} (hn : 0 < history α d m r (j+l)) :
    normalizer α d m r (j+l) * m r (2^j * r) ≤
      weight d (2^j * r) l * ((2 : ℝ)^l)^α := by
  have hu := (wall_le_history α d m r j).trans
    (dyadicWeight_scale (fun t => wall d m r (Nat.log 2 t)) α (Nat.le_add_right j l))
  rw [pow_add, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ)^j ≠ 0)] at hu
  rw [normalizer, weight_add, div_mul_eq_mul_div, div_le_iff₀ hn, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (weight_pos ..).le

/-- The backward wall bound needed by the shrinking-probe test. In a
given row the history need only be positive, with no quantitative floor. -/
theorem Profile.backward
    (h : Profile d (fun i => (2 : ℝ)^(k i) * u i) e) (hk : Tendsto k atTop atTop)
    (hn : ∀ i, 0 < history α d m (u i) (k i)) (l : ℕ) (b : ℝ)
    (hb : ((2 : ℝ)^l)^(e+α) < b) :
    ∀ᶠ i in atTop, normalizer α d m (u i) (k i) *
      m (u i) (((2 : ℝ)^l)⁻¹ * (2^(k i) * u i)) < b := by
  rw [Real.rpow_add (by positivity)] at hb
  have ht := ((h.scale (inv_pos.mpr (by positivity : (0:ℝ) < 2^l))).weight_limit l).mul_const
    (((2 : ℝ)^l)^α)
  filter_upwards [hk.eventually (eventually_ge_atTop l), ht.eventually_lt_const hb] with i hi hu
  refine lt_of_le_of_lt ?_ hu
  have hni := hn i
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hi
  have hs : ((2 : ℝ)^l)⁻¹ * (2^(k i) * u i) = 2^j * u i := by
    rw [hj, Nat.add_comm j l, pow_add, mul_assoc, inv_mul_cancel_left₀ (by positivity)]
  rw [hs, hj]
  rw [hj] at hni
  exact normalizer_wall_le hni

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
