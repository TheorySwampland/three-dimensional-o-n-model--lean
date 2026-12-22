module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Power
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! Exhaust the free boxes at each fixed sink. Only after that
comparison is the sink sent to infinity. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Bridge.Occupation (SeparatedCharge)
open Qualification (amplitude amplitude_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (free_at_chi betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S E F : Finset Site}
  {B m D : ℕ} {ρ C A : ℝ} {b : ℕ → Site}

theorem eventually_marked (hν : IsFreeBoundaryState betaChi ν)
    (hE : E ⊆ S) (hF : F ⊆ S) (hm : Odd m) (ha : 1 ≤ A)
    (h : ∀ᶠ n in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ D → SeparatedCharge ν 0 (b n) S m l
      (A * ((l:ℝ)^(-ρ))^m * twoPoint ν (b n))) :
    ∀ᶠ p in boxes, MarkedTime (law p) (b p.1) E F S m D ρ (2*A) := by
  rw [eventually_curry_iff]
  filter_upwards [h] with n hn
  have ht : Tendsto (fun r => spinTwoPoint (XY.freeLaw betaChi (box r)) (b n))
      atTop (𝓝 (twoPoint ν (b n))) := by
    rw [free_unique hν free_at_chi]
    exact ((continuous_spinTwoPoint 2 (b n)).tendsto _).comp
      (XY.tendsto_freeLaw betaChi_pos.le eventually_subset_box)
  have hp := Threshold.twoPoint_pos hν (b n)
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hp)),
    eventually_subset_box (insert 0 (insert (b n) S))] with r hr hs
  change twoPoint ν (b n) / 2 < spinTwoPoint (XY.freeLaw betaChi (box r)) (b n) at hr
  have hb : b n ∈ box r := hs (by simp)
  refine marked_of_free hν ⟨0,hs (by simp)⟩ ⟨b n,hb⟩ rfl
    (fun x hx => hs (by simp [hx])) hE hF ((half_pos hp).trans hr) hm (by linarith)
    fun l hl hd X Y hu hv hs' hf => (hn l hl hd X Y hu hv hs' hf).trans ?_
  have hA : 0 ≤ A := zero_le_one.trans ha
  linarith only [mul_le_mul_of_nonneg_left hr.le (show 0 ≤ A * ((l:ℝ)^(-ρ))^m by positivity)]

theorem separated_of_charge (hν : IsFreeBoundaryState betaChi ν)
    (hm : Odd m) (hρ : 0 ≤ ρ)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i : ℕ in atTop,
      Charge.Regular (amplitude ν) (-ρ) C (2^i) → ∀ᶠ n in atTop,
        ∀ l : ℕ, 1 ≤ l → l ≤ extent B * 2^i →
          SeparatedCharge ν 0 (b n) (shell B (2^i)) m l
            (K * (((2:ℝ)^i)^ρ * amplitude ν (2^i))^m * ((l:ℝ)^(-ρ))^m *
              twoPoint ν (b n))) :
    SeparatedBound ν b B m ρ C := by
  obtain ⟨K,hK,hk⟩ := h
  let Z := max K ((C / amplitude ν 1)^m)
  have hz : 0 < Z := hK.trans_le (le_max_left _ _)
  refine ⟨2*Z,by positivity,?_⟩
  filter_upwards [hk] with i hi hv
  let V := (2:ℝ)^i
  let R : ℝ := (↑(extent B * 2^i : ℕ) : ℝ)
  let T := amplitude ν (2^i)
  have hp : 0 < V := by unfold V; positivity
  have hT : 0 < T := amplitude_pos hν _
  have hr : V ≤ R := by
    have he : 1 ≤ extent B := by unfold extent; omega
    unfold V R
    exact_mod_cast (Nat.le_mul_of_pos_left (2^i) he)
  have ht : V^ρ * T ≤ R^ρ * T :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hr hρ) hT.le
  have hA : 1 ≤ Z * (R^ρ * T)^m := by
    have hs := hv 1 le_rfl (Nat.one_le_pow _ _ (by decide))
    rw [Nat.cast_one,Nat.cast_pow,Nat.cast_two,one_div,Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity),inv_inv] at hs
    have h₁ := amplitude_pos hν 1
    have h₂ : 1 ≤ C / amplitude ν 1 * (V^ρ * T) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ h₁,one_mul,← mul_assoc]
      exact hs
    have hu := one_le_pow₀ h₂ (n := m)
    rw [mul_pow] at hu
    exact hu.trans (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by positivity) ht _)
      (by positivity) hz.le)
  rw [mul_assoc 2 Z]
  refine eventually_marked hν Finset.subset_union_left Finset.subset_union_right hm hA ?_
  filter_upwards [hi hv] with n hn
  intro l hl hd X Y hu hv' hs hf
  exact (hn l hl hd X Y hu hv' hs hf).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ (by positivity) ht _) (by positivity) hz.le) (by positivity))
    (Threshold.twoPoint_nonneg hν _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
