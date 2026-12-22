module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Bound

/-! First moment with a fixed remote endpoint. A full susceptibility
in the denominator keeps the estimate valid also off the record scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Encounter NearLeg Threshold
open Charge.Tail (radius radius_sub radius_le)
open Dipole.Label (Far)

open Weak
open Critical (slidingConstant slidingConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

theorem distant (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Site → Measure Ω}
      [∀ t, IsFiniteMeasure (μ t)] {J A w a}, Flow F μ J A w a → Interior ν J A →
      ∀ {o i}, block o i ⊆ A → ∀ t,
      (∀ x ∈ block o i, (2:ℝ)^i ≤ dist t x) →
      (∀ x ∈ block o i, J.pair x t ≤ twoPoint ν (x-t)) →
      (∀ x ∈ block o i, ∀ z ∈ block o i, J.visit x t z ≤ Bridge.fourPoint ν x x t z) →
      ∑ x ∈ block o i, a * J.visit x w t ≤
        C * width ν ρ i * mass μ (block o i) := by
  obtain ⟨B,hB,hm⟩ := moments hν hρ hρ' 1
  obtain ⟨Z,hZ,hc⟩ := column hν hρ hρ' 0
  have hs := slidingConstant_pos
  refine ⟨1024 * Z * slidingConstant * (2*B+1),by positivity,?_⟩
  intro Ω _ F μ _ J A w a g h o i hb t hd hp hv
  let K := 1024 * Z * slidingConstant / ((2:ℝ)^i)^3
  have hk : 0 < K := by unfold K; positivity
  have he (x) (hx : x ∈ block o i) :
      a * J.visit x w t ≤ K * charge J w a (duration ν ρ i) (block o i) x := by
    refine (average hν hc h hb hx g.radius _ (hd _ hx) (hp _ hx) (hv _ hx)).trans
      (mul_le_mul_of_nonneg_right ?_ (charge_nonneg _ _ g.radius (duration_pos hν _ _).le _ _))
    have hu := Long.Outward.outer_density hν (R := 2^i) (x := t-x) (by positivity)
      (by rw [← dist_eq_norm,Nat.cast_pow,Nat.cast_ofNat]; exact hd _ hx)
    have hy := boxSum_pos hν (2^i)
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hy.le)
      (by positivity : 0 ≤ 1024*Z)).trans_eq ?_
    rw [boxDensity,Nat.cast_pow,Nat.cast_ofNat]
    unfold K
    field_simp
  have hsum := Finset.sum_le_sum he
  rw [← Finset.mul_sum _ _ K,g.sum hb] at hsum
  have hrow := hm g h hb
  rw [pow_one] at hrow
  refine hsum.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hrow zero_le_two) le_rfl) hk.le).trans_eq ?_)
  unfold K duration
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
