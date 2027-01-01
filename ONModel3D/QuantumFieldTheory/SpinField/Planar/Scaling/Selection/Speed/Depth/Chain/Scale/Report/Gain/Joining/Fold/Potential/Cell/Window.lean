module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Estimate

/-! Inside any sublinear time span, a quadratic initial radius absorbs all fixed exponential losses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

set_option maxHeartbeats 900000

namespace Cell

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)

open Actual.Jet (next_weight point)
open Actual.Update.Ring (Step)
open Center (corrected)

variable (he : Screen ν η) (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)


open Asymptotics

variable {L : ℕ → ℝ} (hL : Tendsto L l atTop)
    (hs₀ : L =o[l] fun s => (R s:ℝ))

include hL hs₀ in
theorem near (B : ℝ) :
    ∀ᶠ s in l, ∀ i : ℕ, (((i:ℤ)-R s).natAbs:ℝ) ≤ B*L s → i < 2*R s ∧ R s ≤ 2*i := by
  filter_upwards [hL.eventually_ge_atTop 1,
    (hs₀.const_mul_left (2*B+1)).bound one_pos] with s hs hr i hi
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hr
  have h₀ : 2*((i:ℤ)-R s).natAbs < R s := by
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    linarith only [hs,hi,(le_abs_self _).trans hr]
  omega

include hL hs₀ in
theorem shrink (B E : ℝ) {d c C : ℝ} (hd : 0 < d) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ s in l, ∀ i : ℕ, (((i:ℤ)-R s).natAbs:ℝ) ≤ B*L s → ∀ M : ℕ, L s^2 ≤ M →
      C * (discount 1 (i-R s) * exp (-(d*(M:ℝ))) + exp (-(c*R s))) ≤ exp (-(E*L s)) := by
  filter_upwards [hL.eventually_ge_atTop 1,hL.eventually_ge_atTop (2*C),
    hL.eventually_ge_atTop ((B+E+1)/d),(hs₀.const_mul_left (E+1)).bound hc]
    with s hs h₀ h₁ h₂ i hi M hM
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h₂
  have h₃ : (E+1)*L s ≤ c*R s := (le_abs_self _).trans h₂
  have h₄ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h₁) (zero_le_one.trans hs)
  have hx : discount 1 (i-R s) * exp (-(d*M)) ≤ exp (-((E+1)*L s)) := by
    rw [discount,← Real.exp_add,Real.exp_le_exp]
    linarith only [hi,h₄,mul_le_mul_of_nonneg_left hM hd.le]
  have hy := Real.exp_le_exp.mpr (neg_le_neg h₃)
  refine (mul_le_mul_of_nonneg_left (add_le_add hx hy) hC.le).trans ?_
  rw [← two_mul,← mul_assoc,mul_comm C]
  refine (mul_le_mul_of_nonneg_right (h₀.trans (show L s ≤ exp (L s) by linarith only [Real.add_one_le_exp (L s)])) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

include b h he ht hL hs₀ in
theorem precise (B E : ℝ) (n k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i : ℕ, (((i:ℤ)-R s).natAbs:ℝ) ≤ B*L s →
      ∀ M : ℕ, L s^2 ≤ M →
      Comparison hκ hq hc Y F (corrected hκ hq F V) T s x i n (2*k) M (exp (-(E*L s))) := by
  obtain ⟨d,hd,c,hc',h₀⟩ := estimate b h he ht n k hk
  obtain ⟨C,hC,hf⟩ := h₀ 1 one_pos
  filter_upwards [hf,near hL hs₀ B,shrink hL hs₀ B E hd hc' hC]
    with s hf hn hp x hx i hi M hM
  obtain ⟨h₁,h₂⟩ := hn i hi
  exact (show _ ≤ _ from hf x hx i h₁ h₂ M).trans (hp i hi M hM)

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
