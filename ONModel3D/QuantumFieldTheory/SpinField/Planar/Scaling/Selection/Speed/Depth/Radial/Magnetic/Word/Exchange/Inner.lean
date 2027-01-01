module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from the clipped thin report through the common outer record. The inner self-test and one sparse joint test remove the raw marker before the word is assembled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real TreeJet WordJet PowerSeries
open Wedge (Matches tolerance)
open scoped Classical Topology

variable {Ω I J O : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype O]
    {Q : Model Ω} {P : Kernel Ω I} {Y : Kernel Ω J} {T : Kernel Ω O}
    {k : ℕ} {r δ η M E B c : ℝ} {f : I → Direction} {u v : J → Direction}

theorem tolerance_small (k : ℕ) : tolerance k ≤ 1 := by
  rw [tolerance,inv_le_one₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) k]

def innerFee (k : ℕ) := 24*((k:ℝ)+1)+5

theorem inner (hM : 0 ≤ M) (he : η*M ≤ E)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (ho : ∀ i, 0 < Q.charge Y i)
    (hc : Matches Q Y k r u (source Q P f Y) E)
    (h₀ : Q.Accurate Y P (Expense.empty Ω) k r δ η)
    (h₁ : Q.Accurate Y P T k r δ η)
    (hs : Q.Faithful Y k r (tolerance k) η)
    (ht : Q.Faithful (Y.join T) k r (tolerance k) η)
    (hf : ∀ i, testNorm k r (f i) ≤ M) (hb : ∀ i, testNorm k r (u i) ≤ M)
    (a : O → Direction) (ha : ∀ i, testNorm k r (a i) ≤ 1) :
    testNorm k r (source Q P f T a - source Q Y u T a) ≤ innerFee k * E := by
  let v := Q.predict Y P k r δ f
  have hv (i) : testNorm k r (v i) ≤ 3*M := Q.predict_bound Y P hd hu f hf i (ho i)
  have hdist := distance hc (project h₀ hM hf) hs hM hb hv
  have hj := joint_change ht (Wedge.tolerance_pos k).le (by positivity)
    (difference hb hv) ha
  have hh : testNorm k r (source Q P f T a - source Q Y v T a) ≤ η*M :=
    (Q.replace Y P T h₁ f a hM zero_le_one hf ha).trans_eq (by rw [mul_one])
  have ha' := (map_sub_le_add ..).trans (add_le_add hh hj)
  rw [sub_sub_sub_cancel_right] at ha'
  refine ha'.trans ?_
  have h₃ : (1+tolerance k)*Q.fare Y k r (u-v) ≤ 2*Q.fare Y k r (u-v) :=
    mul_le_mul_of_nonneg_right (by linarith only [tolerance_small k]) (Q.fare_nonneg ..)
  have h₄ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k)
  unfold innerFee
  linarith only [h₃,h₄,he,hdist]

def outerFee (k : ℕ) := 2*((k:ℝ)+1)*(innerFee k+6)

theorem outer {g : O → Direction}
    (hM : 0 ≤ M) (he : η*M ≤ E)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (ho : ∀ i, 0 < Q.charge Y i) (hp : ∀ i, 0 < Q.charge T i)
    (hc : Matches Q Y k r u (source Q P f Y) E)
    (hg : Matches Q T k r g (source Q P f T) E)
    (h₀ : Q.Accurate Y P (Expense.empty Ω) k r δ η)
    (h₁ : Q.Accurate Y P T k r δ η)
    (h₂ : Q.Accurate T Y (Expense.empty Ω) k r δ η)
    (hs : Q.Faithful Y k r (tolerance k) η)
    (ht : Q.Faithful (Y.join T) k r (tolerance k) η)
    (hw : Q.Faithful T k r (tolerance k) η)
    (hf : ∀ i, testNorm k r (f i) ≤ M) (hb : ∀ i, testNorm k r (u i) ≤ M)
    (hv : ∀ i, testNorm k r (g i) ≤ M) :
    Q.fare T k r (g - Q.predict T Y k r δ u) ≤ outerFee k*E := by
  have h : Matches Q T k r (Q.predict T Y k r δ u) (source Q P f T) (innerFee k*E + η*M) := by
    intro a ha
    have h' := (map_add_le_add ..).trans (add_le_add
      (inner hM he hd hu ho hc h₀ h₁ hs ht hf hb a ha) (project h₂ hM hb a ha))
    rwa [sub_add_sub_cancel] at h'
  refine (distance hg h hw hM hv (fun i => Q.predict_bound T Y hd hu u hb i (hp i))).trans ?_
  rw [outerFee,mul_assoc (2*_)]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
