module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The common endpoint reading cancels exactly. The remaining
terminal charge vanishes after the lengths tend to infinity,
while the left charge is bounded by a half-disk tail at the pivot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift

open Set MeasureTheory Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M K A P N c ε : ℝ}
    {H : ℝ → ℝ → ℝ} {E : ℝ → ℝ}

variable (hs : StripEntropy S M) (he : ExteriorDecay S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) (ha : 0 < A) (h : Data S A H E)

include hs he in
theorem tail_nonneg (a : ℝ) : 0 ≤ Erase.tail S a :=
  integral_nonneg fun _ => Erase.B_nonneg hs he _

include hs he hK hh in
theorem tail_mono {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    Erase.tail S b ≤ Erase.tail S a :=
  setIntegral_mono_set ((Erase.integrable_B hs he hK hh).mono_set (Ioi_subset_Ioi ha))
    (.of_forall fun _ => Erase.B_nonneg hs he _) (.of_forall fun _ hx => Ioi_subset_Ioi hb hx)

include hs he hK hh ha h

theorem Data.spend (hn : 10*A ≤ N) :
    IntervalIntegrable (residual H E N) volume (2*A) N ∧
      (∫ l in (2*A)..N, |residual H E N l|) ≤ 4*Erase.tail S A + tip H E N := by
  obtain ⟨hl,h₁⟩ := h.early hs he hK hh ha hn
  obtain ⟨hr,h₂⟩ := h.late hs he hK hh ha hn
  exact ⟨hl.trans hr,by
    rw [← intervalIntegral.integral_add_adjacent_intervals hl.abs hr.abs]
    exact add_le_add h₁ h₂.le⟩

theorem Data.pay (hp : 10*A ≤ P) (hc : 0 ≤ c)
    (hh' : ∀ N, P ≤ N → 4*Erase.tail S A + tip H E N ≤ c) :
    |mean H A P| ≤ 7*A*c := by
  have hu : Quota (residual H E) A P c := fun N hn => by
    obtain ⟨hi,hl⟩ := h.spend hs he hK hh ha (hp.trans hn)
    exact ⟨hi,hl.trans (hh' N hn)⟩
  have hsame : row H A = row (residual H E) A := funext (row_eq H E A)
  rw [mean,hsame]
  exact hu.cost h.measurable_residual ha hp hc

theorem uniform (hp : 10*A ≤ P) : |mean H A P| ≤ 100*A*Erase.tail S 0 := by
  have hm := tail_mono hs he hK hh le_rfl ha.le
  have hh' (N : ℝ) (hn : P ≤ N) : 4*Erase.tail S A + tip H E N ≤ 8 * Erase.tail S 0 := by
    linarith only [hm,(h.tip_bounded hs he hK hh ha (hp.trans hn)).2]
  have ht := tail_nonneg hs he 0
  exact (h.pay hs he hK hh ha hp (by positivity) hh').trans
    (by linarith only [mul_nonneg ha.le ht])

theorem eventually (hε : 0 < ε) :
    ∀ᶠ P in atTop, |mean H A P| ≤ 100*A*Erase.tail S (A/4) + ε := by
  obtain ⟨P₀,h₀⟩ := eventually_atTop.mp
    ((h.tip_limit hs he hK hh ha).eventually_le_const (show 0 < ε/(7*A) by positivity))
  have hm := tail_mono hs he hK hh (by positivity : 0 ≤ A/4)
    (by linarith only [ha] : A/4 ≤ A)
  have hk := tail_nonneg hs he (A/4)
  filter_upwards [eventually_ge_atTop P₀,eventually_ge_atTop (10*A)] with P hp hp'
  have hb (N : ℝ) (hn : P ≤ N) : 4*Erase.tail S A + tip H E N ≤
      4*Erase.tail S (A/4) + ε/(7*A) :=
    add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num)) (h₀ N (hp.trans hn))
  refine (h.pay hs he hK hh ha hp' (by positivity) hb).trans ?_
  rw [mul_add,mul_div_cancel₀ _ (by positivity : 7*A ≠ 0)]
  linarith only [mul_nonneg ha.le hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift
end
