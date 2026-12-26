module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Charged

/-! Gaussian penalties on the exterior axes keep both stability and the
charge symmetry. The spatial evolution omits only the penalized axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked

open LeeYang
open Large.Plane (Charged)

variable {I : Type} [Fintype I] {N : ℕ+} {a b : Fin N} {U : (I → Spin N) → ℝ}

private theorem charged_pin (h : Charged b a U) (hab : a ≠ b) (i : I) {j : Fin N}
    (ha : a ≠ j) (hb : b ≠ j) {τ : ℝ} (hτ : 0 ≤ τ) :
    Charged b a (fun σ => U σ - τ * (bias i j σ)^2) := by
  classical
  let _ : Nonempty I := ⟨i⟩
  let f : I → ℝ := Pi.single i 1
  let c (k : Fin N) := if k = j then (0 : ℝ) else 1
  have hf (l : I) : 0 ≤ f l := by
    rw [show f = Pi.single i 1 from rfl, Pi.single_apply]
    exact ite_nonneg zero_le_one le_rfl
  have hc (k : Fin N) : |c k| ≤ 1 := by unfold c; split <;> simp
  have hca : c a = 1 := ite_eq_right ha
  have hcb : c b = 1 := ite_eq_right hb
  suffices Charged b a (fun σ => U σ + τ * energy f c σ) by
    convert this.shift (-τ) using 1
    funext σ
    unfold f c
    rw [energy_pin]
    ring
  obtain ⟨hu,P,r,hs,hi,hr⟩ := h
  have hv (l : Fin N) : spatial b f c l none = 0 := by simp [spatial]
  refine ⟨hu.add ((continuous_energy f c).const_mul _),_,r,
    hs.evolve hv (directions_spatial b hf hc) hτ,
    fun m => (hi m).evolve hab.symm hca _ _,fun x hx => ?_⟩
  obtain ⟨M,hM⟩ := hr x hx
  have hl := hM.evolve hx (beam_none f b) hv hτ (tendsto_level I)
  have he (σ : I → Spin N) :
      Complex.exp ((τ : ℂ) * gain b (beam f b) (spatial b f c) σ) *
          ((Real.exp (U σ+r) : ℂ) * Complex.exp (signal b x σ)) =
        (Real.exp (U σ + τ * energy f c σ + r) : ℂ) * Complex.exp (signal b x σ) := by
    rw [gain_spatial hcb, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_comm (τ * _), add_right_comm]
  simp_rw [he] at hl
  exact ⟨_,hl⟩

theorem charged_pins (h : Charged b a U) (hab : a ≠ b) {A : I → Fin N → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (ha : ∀ i, A i a = 0) (hb : ∀ i, A i b = 0) :
    Charged b a (fun σ => U σ - ∑ i, ∑ j, A i j * (bias i j σ)^2) := by
  classical
  have hs (S : Finset (I × Fin N)) :
      Charged b a (fun σ => U σ - ∑ p ∈ S, A p.1 p.2 * (bias p.1 p.2 σ)^2) := by
    induction S using Finset.induction_on with
    | empty => simpa using h
    | @insert p S hp ih =>
      by_cases he : a = p.2
      · simpa only [Finset.sum_insert hp, ← he, ha, zero_mul, zero_add] using ih
      by_cases hf : b = p.2
      · simpa only [Finset.sum_insert hp, ← hf, hb, zero_mul, zero_add] using ih
      convert charged_pin ih hab p.1 he hf (hA p.1 p.2) using 1
      funext σ
      rw [Finset.sum_insert hp, sub_sub, add_comm (A p.1 p.2 * _)]
  simpa only [Fintype.sum_prod_type] using hs Finset.univ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked
end
