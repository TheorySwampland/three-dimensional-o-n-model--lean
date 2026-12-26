module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Pendant
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Increment
import Mathlib.Tactic

/-! Conditioning on an adaptive subrecord only reduces the mean entropy
of the fresh probe group. The number of selected pendants is charged
before any adaptive decisions are made. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information Precise
open Moderate.Variance (chance)
variable {p : ℝ}

theorem sum_tickets (p : ℝ) (T : Type) [Fintype T] [DecidableEq T] :
    (∑ ω : T → Bool, coin p ω * tickets ω) = Fintype.card T * p := by
  classical
  have he (x : T) :
      (∑ ω : T → Bool, coin p ω * (if ω x then (1:ℝ) else 0)) = p := by
    let f (y : T) (b : Bool) :=
      (if b then p else 1-p) * (if y = x then (if b then 1 else 0) else 1)
    have hv (ω : T → Bool) : coin p ω * (if ω x then 1 else 0) = ∏ y, f y (ω y) := by
      unfold f
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true, coin]
    have hi (y : T) : ∑ b, f y b = if y = x then p else 1 := by
      rw [Fintype.sum_bool]
      by_cases hx : y = x <;> simp [f, hx]
    simp only [hv, ← Fintype.prod_sum, hi, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp only [tickets, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable [DecidableEq T] {κ : Type} [Fintype κ]
  {H : Config T N → ℝ} {Q : (T → Bool) → History T N}

theorem entropy_mono (hab : a ≠ b) (hH : Continuous H)
    (B : Channel (T → Spin N) κ) (hq : Reads a b Q) (ω : T → Bool) :
    mean H (fun σ => B.entropy (record hab hH (Q ω σ) σ)) ≤
      mean H (fun σ => B.entropy (record hab hH (chosen ω) σ)) := by
  let Q' := fun _ : Config T N => chosen ω
  have ha : Adapted a b Q' := fun _ _ _ => rfl
  have hm : Record.Levels Q' := fun S => by
    by_cases he : chosen ω = S <;> simp [Q', he]
  have hv := mean_increment hab hH B (hq ω).1 (hq ω).2.1 ha hm (hq ω).2.2
  rw [mean_sub hH (entropy_tame hab hH B hm) (entropy_tame hab hH B (hq ω).2.1)] at hv
  refine sub_nonneg.mp (le_trans ?_ hv.ge)
  exact Record.mean_nonneg fun σ => (B.rebase (posterior hab hH (Q ω) σ)).entropy_nonneg
    (posterior hab hH Q' σ)

theorem expected_entropy_le (hab : a ≠ b) (hH : Continuous H)
    (B : Channel (T → Spin N) κ) (hq : Reads a b Q) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Variance.chance p H (fun ω σ => B.entropy (record hab hH (Q ω σ) σ)) ≤
      ∑ ω, coin p ω * mean H (fun σ => B.entropy (record hab hH (chosen ω) σ)) :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (entropy_mono hab hH B hq ω)
    (Record.coin_nonneg hp hp' ω)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
