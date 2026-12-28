module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Deficit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Gap
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Result

/-! A sequence of historical minima cannot lose a fixed fraction of
its deficit at an earlier scale. Thus the small-scale amplification
test need only be applied along sequences whose box deficit tends to
zero. A separate route uses the actual second-harmonic box sums. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian
open IntegerCharge.Growth.History (State)
open Charge (gap)
open scoped Topology

variable {ν : State}

private theorem minimum_sequence (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ c : ℝ, 0 < c → ∃ j : ℕ, gap ν (2^j) < c) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      Tendsto (fun n => gap ν (2^(u n))) atTop (𝓝 0) ∧
      ∀ n i, i ≤ u n → gap ν (2^(u n)) ≤ gap ν (2^i) := by
  let D (i : ℕ) := gap ν (2^i)
  have hs (j : ℕ) := (Finset.Iic j).exists_min_image D ⟨j,Finset.mem_Iic.mpr le_rfl⟩
  choose v hv using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  choose u hu hm using fun n => hs (v n)
  have ht : Tendsto (fun n => D (u n)) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (gap_pos hν _).le)
      (fun n => (hm n _ (Finset.mem_Iic.mpr le_rfl)).trans (hv n).le)
  refine ⟨u,tendsto_atTop.mpr fun b => ?_,ht,fun n i hi => hm n i
    (Finset.mem_Iic.mpr (hi.trans (Finset.mem_Iic.mp (hu n))))⟩
  obtain ⟨i,_,hi⟩ := hs b
  filter_upwards [ht.eventually_lt_const (show 0 < D i from gap_pos hν _)] with n hn
  by_contra! he
  exact hn.not_ge (hi _ (Finset.mem_Iic.mpr he.le))

/-- A dyadic form of the conditional amplification estimate. The
constant is uniform in the dilation, while the tail may depend on it. -/
theorem gap_of_amplification (hν : IsFreeBoundaryState betaChi ν)
    {C σ : ℝ} (hσ : 0 < σ)
    (ha : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      Tendsto (fun n => gap ν (2^(u n))) atTop (𝓝 0) →
      ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        gap ν (2^(u n-k)) / gap ν (2^(u n)) ≤ C * ((1/2 : ℝ)^k)^σ + ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c ≤ gap ν (2^j) := by
  by_contra! h
  obtain ⟨u,hu,ht,hm⟩ := minimum_sequence hν h
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).rpow_const (.inr hσ.le)
  rw [Real.zero_rpow hσ.ne'] at he
  have hk := he.const_mul C
  rw [mul_zero] at hk
  obtain ⟨k,h₁,h₂⟩ := ((eventually_ge_atTop 3).and
    (hk.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num))).exists
  obtain ⟨n,hn⟩ := (ha u hu ht k h₁ (1/2) (by norm_num)).exists
  have h₃ := (one_le_div (gap_pos hν _)).mpr (hm n (u n-k) (Nat.sub_le ..))
  linarith only [h₂,h₃,hn]

theorem upper_of_charge_history (hν : IsFreeBoundaryState betaChi ν)
    {δ A : ℝ} (hδ : 0 < δ) (hA : 1 ≤ A)
    (hg : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < C ∧ ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      boxSum ν R / boxSum ν r ≤ C * ((R : ℝ) / r)^(2-ε) := by
  obtain ⟨ζ,hζ,h⟩ := Charge.regular_gap hν hδ hA (Dipole.fixed_leg_bound hν)
    (Dipole.across_bound hν) (Encounter.encounter_bound hν hδ hA)
  have ht : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  exact upper_of_gap hν hζ (hg.mp (ht.eventually h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
