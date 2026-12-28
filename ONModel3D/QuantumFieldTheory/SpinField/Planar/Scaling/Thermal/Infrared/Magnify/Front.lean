module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Contraction

/-! Apply the same wall experiment with the moving inner radius as unit.
A first-moment condition retained on each row suffices for the upper
limit, and every auxiliary angular test survives a later subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify

open Filter
open scoped Topology

variable {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {S : ℕ → ℝ}
  {C D M K Δ : ℝ} {j b n : ℕ}

theorem retain (h : Initial L G H D) (S : ℕ → ℝ) (j : ℕ) :
    ∀ i, ∀ᶠ a in atTop, 1 ≤ S i → (L a).cost G H (S i) (2^j*S i) ≤ D := by
  intro i
  by_cases hi : 1 ≤ S i
  · have hu : S i ≤ 2^j*S i :=
      le_mul_of_one_le_left (zero_le_one.trans hi) (one_le_pow₀ one_le_two)
    exact (h.eventually_cost hi hu).mono fun _ hv _ => hv
  exact Eventually.of_forall fun _ h₁ => (hi h₁).elim

theorem Rate.at_front (h : Rate L S Δ K n) (hK : 1 ≤ K)
    (hc : ∀ᶠ i in atTop, Ready (L i) C M) (hC : 0 < C) (hM : 0 < M)
    (hH : H.Inside) (hS : Tendsto S atTop atTop) (hb : max 7 n ≤ b)
    (hu : IsBoundedUnder (· ≤ ·) atTop (front L G H S j)) :
    limsup (front L G H S (j+b)) atTop ≤
      M*K * limsup (whole L G H S j) atTop +
      M*K * ((2:ℝ)^b)^(-(4*Δ)) * limsup (front L G H S j) atTop := by
  have hr : ∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ (2:ℝ)^j * S i :=
    (hS.eventually_ge_atTop 1).mono fun _ hi =>
      ⟨hi, le_mul_of_one_le_left (zero_le_one.trans hi) (one_le_pow₀ one_le_two)⟩
  have hv := h.bound (r := S) (z := fun _ => 1) hK hc hC hM G hH
    (by positivity : 0 < (2:ℝ)^j) hb hr (fun _ => zero_le_one) (by
      simp only [one_mul]
      exact hu)
  have he (i) : (2:ℝ)^b * (2^j * S i) = 2^(j+b)*S i := by
    rw [pow_add, mul_comm ((2:ℝ)^j) ((2:ℝ)^b), mul_assoc]
  simp only [one_mul, he] at hv
  exact hv

theorem Rate.front_comp (h : Rate L S Δ K n) (hK : 1 ≤ K)
    (hc : ∀ᶠ i in atTop, Ready (L i) C M) (hC : 0 < C) (hM : 0 < M)
    (hH : H.Inside) (hS : Tendsto S atTop atTop) (hb : max 7 n ≤ b)
    (hu : ∀ᶠ i in atTop, front L G H S j i ≤ D)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    limsup (front L G H S (j+b) ∘ φ) atTop ≤
      M*K * limsup (whole L G H S j ∘ φ) atTop +
      M*K * ((2:ℝ)^b)^(-(4*Δ)) * limsup (front L G H S j ∘ φ) atTop :=
  (h.comp hφ).at_front hK (hφ.eventually hc) hC hM hH (hS.comp hφ) hb
    (isBoundedUnder_of_eventually_le (hφ.eventually hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify
end
