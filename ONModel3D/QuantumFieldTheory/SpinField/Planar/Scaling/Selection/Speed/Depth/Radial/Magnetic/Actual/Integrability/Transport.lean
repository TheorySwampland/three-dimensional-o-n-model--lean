module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Temporal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Sum the propagated small-test bounds with the given window
weight, choosing its exponent after the requested precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset MeasureTheory Reference NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Reverse (normAt normAt_nonneg normAt_mono lift clipped_contract mass)
open Real (exp)
open Meet.Green (discount discount_pos)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N M i d k s l n t j o : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A}
    {κ a ε γ B C D P c ω : ℝ} {ν : ProbabilityMeasure Ω}
    {F : Reverse.Row A s} {G : ℕ → Reverse.Row A s}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)

set_option maxHeartbeats 1400000 in
theorem transport (hν : IsFreeBoundaryState betaChi ν)
    (hε : ε ≤ (Reverse.charge hν).choose) (hε' : ε ≤ (Reverse.space hν).choose)
    (k d t l : ℕ) (hk : 2 ≤ k) :
    ∃ ω > (0:ℝ), ∀ γ ∈ Set.Ioo (0:ℝ) ω, ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r s n o : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ),
      (0:Site) ∉ K.cell → 0 < r →
      (∀ j < n, Temporal.Realized ν hc (q j) ε (Reverse.charge hν).choose_spec.2.choose (n-j)) →
      (∀ j < n, K.push (q j) = q (j+1)) → n ≤ s → 4 ≤ s → exp n ≤ 1+(s:ℝ) →
      ∀ {D : ℝ} {G : ℕ → Reverse.Row A s}, 0 ≤ D →
      (∀ j < n, Fine (q j) k d (t+2) l (D*discount γ (j-o)) (G j) ∧ G j 1 = 0) →
      ∀ j ≤ n, Fine (q j) (2*k) (d+1) t (l+2) (C*D*discount γ (j-o))
        (Reverse.backward (Reverse.predict hc hκ hq s) G n j) := by
  obtain ⟨c,hc',h⟩ := (Reverse.charge hν).choose_spec.2.choose_spec k hk
  obtain ⟨P,hP,hp⟩ := h d
  obtain ⟨B,hB,b,hb,hs⟩ := (Reverse.space hν).choose_spec.2 k hk
  have h₀ := base_pos hB.le hP b d t
  refine ⟨decay c t,decay_pos hc' _,fun γ hγ => ?_⟩
  let U := base d t B b P
  let W := mass d (decay c t-γ)
  have hU : 0 < U := h₀
  have hW : 0 ≤ W := Reverse.mass_nonneg ..
  refine ⟨U*W+1,by positivity,?_⟩
  intro A _ _ _ _ r s n o K q κ hc hκ hq ho hr hreal hstep hn h4 he D G hD hG j hj
    N hN f a ha F hF hf hx
  rw [Reverse.on_word]
  have hd := discount_pos γ (j-o)
  refine le_trans (roll (D := U*D*(1+N)^((d+1):ℕ)) (d := d) (n := n-j)
    (j := j) (o := o) (t := t) hF (by positivity) ha.1 hγ.1.le hγ.2 ?_) ?_
  · intro i hi
    have hi' : j+i < n := by omega
    have hG' := hG _ hi'
    have hD' := mul_nonneg hD (discount_pos γ (((j+i:ℕ):ℤ)-o)).le
    have ht (v : ℕ) (hv : v < n-j) : K.push (q (j+v)) = q (j+v+1) := hstep _ (by omega)
    have hex := (Real.exp_le_exp.mpr (Nat.cast_le.mpr (by omega : i ≤ n))).trans he
    have hp' := hp hc hκ (q := fun v => q (j+v)) (fun v => hq (j+v)) hN ho hr hε
      (hreal j (by omega)) ht hi.le (by omega) h4 hex hD' (hG'.1.cost (by omega) hG'.2) f
    have hs' := pass hc hκ (q := fun v => q (j+v)) (fun v => hq (j+v)) hN
      (fun v hv => ht v (hv.trans hi)) hk hb hB.le hD' hG'.1
      (fun v hv hv' hw h4 => hs hc hκ _ hv hε' (hreal j (by omega)) ht hi.le hv' hw h4)
      f ha hF hf (by rw [show t+1+1+l = t+(l+2) by omega]; exact hx)
    rw [mul_assoc _ (1+B)] at hs'
    have hi'' := trade (N := N) (i := i) (d := d) (ω := c) (t := t) hF hD' ha.1
      (mul_nonneg (by positivity) (overhead_pos d (t+1) b).le) hP.le hs'
      (hp'.trans (mul_le_mul_of_nonneg_left hf (by positivity)))
    unfold U base
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hi''
  change U*D*(1+(N:ℝ))^(d+1)*discount γ (j-o)*W*(a^t*F) ≤ _
  calc
    _ = U*W*D*discount γ (j-o)*(1+(N:ℝ))^(d+1)*(a^t*F) := by ring
    _ ≤ _ := by have := ha.1; gcongr; exact le_add_of_nonneg_right zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
