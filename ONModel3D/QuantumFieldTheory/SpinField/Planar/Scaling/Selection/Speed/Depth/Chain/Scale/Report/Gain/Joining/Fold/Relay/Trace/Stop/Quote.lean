module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Pick the clock once and use it at every stopping scale. Only its precision fields depend on the requested error exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Stop

open Critical Filter Network MeasureTheory
open Network.Flow.Mark (Book)
open Relay.Clock (Fund Budget)
open Real (exp)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ} {F : Flow.Frame κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D A₀ C b₀ M σ α H : ℝ} {m N j k B K : ℕ} {a : Fund ν b D A₀ C b₀ B}

structure Quote (t : Fee κ) (F : Flow.Frame κ) (m N K j B : ℕ) (σ α H M : ℝ) : Prop where
  radius : t.r = Arm.test σ t.k j
  scale : 1 ≤ B
  length : j+j ≤ t.m
  fee : t.Paid 1 0 1
  decay : t.rate B ≤ 1
  first : 6*exp (σ*j) ≤ t.B^j
  low : t.η ≤ 1
  tight : ∀ d ≤ Layout.size m j, (d:ℝ)^3*(t.η*exp (H*j)) ≤ 1
  absorb : exp (-1*j)+exp (α/2*j) ≤ exp (α*j)
  guard : Finish.Guard j K σ α H M t.η ((6*F.period)^3) (6*F.period) t.u.M₀
  expense : ∀ i ≤ j, ∀ r : ℝ, 1 ≤ r → r ≤ (B:ℝ)*(j:ℝ)^K →
    Allowance t j i r σ α (M+3) H

theorem growth_positive (a : Fund ν b D A₀ C b₀ B) : 2 ≤ growth a.u := by
  unfold growth
  linarith only [Clock.base_one a.u 2]

set_option maxHeartbeats 1400000 in
theorem issue (a : Fund ν b D A₀ C b₀ B) (F : Flow.Frame κ) (k K m N : ℕ)
    (hB : 1 ≤ B) (hσ : 0 < σ) (hα : σ ≤ α) (hα' : α ≤ 1) (hM : 0 ≤ M) :
    ∃ t : Budget a.u k 2 2 σ, ∀ᶠ j : ℕ in atTop, ∀ hj : 1 ≤ j,
      Quote (t.fee (Arm.test σ k j) j hj) F m N K j B σ α (growth a.u) M := by
  obtain ⟨t,ht⟩ := reserve a.u k 2 σ (Finish.target m N M (growth a.u))
  have hv {j : ℕ} := Finish.volume_price (j := j) (a := a) t ht hM
    (zero_le_two.trans (growth_positive a))
  have he := uniform t hσ hα hα' (hv (j := 1) le_rfl).1 B K
  have hs := Finish.supply hσ hα hα' (growth_positive a) M ((6*F.period)^3)
    (6*F.period) a.u.M₀ K
  have hσ' := hσ.trans_le hα
  refine ⟨t,?_⟩
  filter_upwards [he,hs,Clock.beginning (show σ < 2 by linarith only [hα,hα']),
    Lag.Band.factor (half_lt_self hσ') one_pos 2] with j h₁ h₂ h₃ h₄ hj
  have hu : exp (-1*j) ≤ exp (α/2*j) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [hσ']) (Nat.cast_nonneg _))
  rw [one_mul,two_mul] at h₄
  have hz : exp (-t.c*j) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.positive.le) (Nat.cast_nonneg _))
  obtain ⟨_,ht₀,ht₁⟩ := hv hj
  exact ⟨rfl,hB,by change j+j ≤ 2*j; omega,settled t hj hσ _,a.decay.le,
    h₃.trans (t.initial _ hj),hz,ht₁,(add_le_add hu le_rfl).trans h₄,h₂ _ ht₀,h₁ hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Stop
end
