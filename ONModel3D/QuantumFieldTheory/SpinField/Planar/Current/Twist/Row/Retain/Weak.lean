module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A uniform distant endpoint bound on approximately free intact cells. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak

open MeasureTheory NonGaussian
open NonGaussian.Relative
open NonGaussian.Relative.Weak (State)
open NonGaussian.Encounter NonGaussian.NearLeg NonGaussian.Threshold
open NonGaussian.Dipole.Label (Far)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J : State}
  {A Z : Finset Site} {δ ε : ℝ}
open NonGaussian.Charge.Tail (radius)
open Critical (slidingConstant slidingConstant_pos)

variable {ρ : ℝ}

/-- A remote endpoint may be arbitrarily far from the intact cell.
At each prescribed maximum cell scale the same positive tolerance
works for all finite graphs, entrance sites and remote endpoints. -/
theorem distant (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Site → Measure Ω}
      [∀ t, IsFiniteMeasure (μ t)] {J A w a}, Flow F μ J A w a → Interior ν J A δ →
      ∀ {o i}, i ≤ N → block o i ⊆ A → ∀ t,
      (∀ x ∈ block o i, (2:ℝ)^i ≤ dist t x) →
      (∀ x ∈ block o i, J.pair x t ≤ twoPoint ν (x-t) + δ) →
      (∀ x ∈ block o i, ∀ z ∈ block o i, J.visit x t z ≤ Bridge.fourPoint ν x x t z + δ) →
      ∑ x ∈ block o i, a * J.visit x w t ≤
        C * width ν ρ i * mass μ (block o i) := by
  obtain ⟨B,hB,hm⟩ := moments hν hρ hρ' 1
  obtain ⟨Z,hZ,hc⟩ := Relative.column hν hρ hρ' 0
  have hs := slidingConstant_pos
  refine ⟨2048 * (Z * slidingConstant) * (2*B+1),by positivity,?_⟩
  intro N
  obtain ⟨ε,hε,hp⟩ := hm N
  obtain ⟨u,hu,hh⟩ := uniform N (Budget ν ρ (Z*slidingConstant))
    (budget hν ρ (mul_pos hZ hs))
  have hδ := lt_min hε hu
  refine ⟨_,hδ,?_⟩
  intro Ω _ F μ _ J A w a g h o i hi hb t hd hpair hv
  let K := 2048 * (Z * slidingConstant) / ((2:ℝ)^i)^3
  have hk : 0 < K := by unfold K; positivity
  have he (x) (hx : x ∈ block o i) :
      a * J.visit x w t ≤ K * charge J w a (duration ν ρ i) (block o i) x := by
    have hr := Long.Outward.outer_density hν (R := 2^i) (x := t-x) (by positivity)
      (by rw [← dist_eq_norm,Nat.cast_pow,Nat.cast_ofNat]; exact hd _ hx)
    have hl : Z * boxDensity ν (radius (t-x)) ≤
        Z * slidingConstant * boxDensity ν (2^i) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hr hZ.le
    exact average hν hc h hb hx g.radius _ (hd _ hx) hl
      (hh hδ (min_le_right ..) i hi) (hpair _ hx) (hv _ hx)
  have hsum := Finset.sum_le_sum he
  rw [← Finset.mul_sum _ _ K,g.sum hb] at hsum
  have hrow := hp g (h.mono hδ (min_le_left ..)) hi hb
  rw [pow_one] at hrow
  refine hsum.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hrow zero_le_two) le_rfl) hk.le).trans_eq ?_)
  unfold K duration
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak
