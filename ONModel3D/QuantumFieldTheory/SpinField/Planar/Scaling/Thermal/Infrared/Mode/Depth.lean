module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Back

/-! A dyadic gap larger than the allowed wall growth absorbs the
normalization of the shrinking dipole. Choose the depth before the
row and then retain the same two-source comparisons at that depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Filter
open scoped Topology

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {r S z : ℕ → ℝ}
  {e γ a N T : ℝ}

def Holds (L : ℕ → Row) (G : ℝ → ℝ) (H A : Dipole) (r S z : ℕ → ℝ)
    (e a N T : ℝ) : Prop :=
  ∀ j : ℕ, ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
    Control (L i) G H A (r i) (radius j (S i)) (z i) e a N T ε

theorem Holds.comp (h : Holds L G H A r S z e a N T) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Holds (L ∘ φ) G H A (r ∘ φ) (S ∘ φ) (z ∘ φ) e a N T :=
  fun j ε hε => hφ.eventually (h j ε hε)

private theorem price (j k : ℕ) (B e γ : ℝ) :
    B * power (-(e+2*γ)) k * (2 * power (e+γ) (j+k)) =
      (2*B*power (e+γ) j) * power (-γ) k := by
  rw [power_add]
  have he : power (-(e+2*γ)) k * power (e+γ) k = power (-γ) k := by
    simp only [power, ← Real.rpow_add (by positivity : (0:ℝ) < 2^k),
      show -(e+2*γ) + (e+γ) = -γ by ring]
  rw [← he]
  ring

theorem Scheduled.holds (h : Scheduled L G H A r S e γ a N T)
    (hγ : 0 < γ) (ha : 0 < a) (hT : 0 < T) (hz : ∀ i, 0 < z i)
    (hb : ∀ j : ℕ, ∀ b : ℝ, ((2:ℝ)^j)^(e+γ) < b →
      ∀ᶠ i in atTop, back L G H r S z j i < b) :
    Holds L G H A r S z e a N T := by
  intro j ε hε
  obtain ⟨B,hB,hs⟩ := h j
  have ht := ((tendsto_rpow_neg_atTop hγ).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2))).const_mul
      (2*B*power (e+γ) j)
  rw [mul_zero] at ht
  let δ := min ε (a/4)
  have hd : 0 < δ := lt_min hε (by positivity)
  obtain ⟨k,hk,hc⟩ := ((hs δ hd).and (ht.eventually_le_const hd)).exists
  filter_upwards [hk,hb (j+k) _ (lt_two_mul_self (power_pos (e+γ) (j+k)))] with i hi hi'
  have hu : z i * (B * power (-(e+2*γ)) k *
      (L i).cost G H (r i) (radius (j+k) (S i))) ≤ δ := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hi'.le (mul_pos hB (power_pos ..)).le).trans
      ((price j k B e γ).trans_le hc)
  have hr := hi.1
  have h' := control hr hi.2 ha hT (hz i) (min_le_right ..) hu
  rw [mul_radius] at h'
  have hd' : δ ≤ ε := min_le_left _ _
  exact ⟨h'.step.trans (mul_le_mul_of_nonneg_right hd' (by positivity)),
    fun Y hy => (h'.upper Y hy).trans (add_le_add le_rfl hd'),
    h'.lower.trans (add_le_add le_rfl hd')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
