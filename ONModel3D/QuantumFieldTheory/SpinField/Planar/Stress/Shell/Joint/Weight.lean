module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Family

/-!
# Averages of continuous tests on finite spin graphs

Strict positivity holds for every finite graph, including disconnected
graphs and arbitrary deletions. No lower bound is used uniformly in
the size of a graph.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint


/-- A continuous weight or a test, expressed in angle coordinates. -/
abbrev Table (I : Type) := (I → Circle) → ℝ

structure Positive {I : Type} (W : Table I) : Prop where
  cont : Continuous W
  pos : ∀ z, 0 < W z

def Reads {I : Type} (F : Table I) (S : Finset I) : Prop :=
  ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w

variable {I : Type} [Fintype I] [DecidableEq I] {S T O : Finset I}
    {V W F G H : Table I}

omit [Fintype I] [DecidableEq I] in
theorem Reads.mono (h : Reads F S) (hs : S ⊆ T) : Reads F T :=
  fun _ _ hz => h _ _ fun i hi => hz i (hs hi)

omit [Fintype I] [DecidableEq I] in
theorem Reads.mul (h : Reads F S) (hg : Reads G S) : Reads (fun z => F z * G z) S :=
  fun _ _ hz => congrArg₂ (· * ·) (h _ _ hz) (hg _ _ hz)

omit [Fintype I] [DecidableEq I] in
theorem Positive.mul (h : Positive W) (hv : Positive V) :
    Positive (fun z => W z * V z) :=
  ⟨h.cont.fun_mul hv.cont, fun z => mul_pos (h.pos z) (hv.pos z)⟩

theorem Positive.margin (h : Positive W) (S : Finset I) : Positive (marginal S W) :=
  ⟨continuous_marginal S h.cont, marginal_pos S h.cont h.pos⟩

theorem reads_margin (S : Finset I) (W : Table I) : Reads (marginal S W) S := by
  intro a b hab
  rw [marginal, marginal, pinned_congr S W hab]

theorem Positive.mass (h : Positive W) (S : Finset I) :
    (∫ z, marginal S W z ∂XY.product I) = 1 := by
  simp only [marginal, integral_div, integral_pinned_one S h.cont,
    div_self (total_pos h.cont h.pos).ne']

omit [DecidableEq I] in
theorem Positive.abs_le (h : Positive W) (hf : Continuous F) (hg : Continuous G)
    {d : ℝ} (hle : ∀ z, |F z| ≤ d * G z) :
    |average W F| ≤ d * average W G := by
  rw [average, average, abs_div, abs_of_pos (total_pos h.cont h.pos), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans ?_)
    (total_pos h.cont h.pos).le
  rw [← integral_const_mul]
  refine integral_mono ((hf.fun_mul h.cont).abs.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((hg.fun_mul h.cont).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)) fun z => ?_
  rw [abs_mul, abs_of_pos (h.pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle z) (h.pos z).le

omit [DecidableEq I] in
theorem square (hW : Continuous W) (hp : ∀ z, 0 ≤ W z)
    (hw : (∫ z, W z ∂XY.product I) = 1)
    (hf : Continuous F) (hh : Continuous H) (hb : ∀ z, |H z| ≤ 1) :
    (∫ z, H z * F z * W z ∂XY.product I)^2 ≤ ∫ z, F z^2 * W z ∂XY.product I := by
  let a := ∫ z, H z * F z * W z ∂XY.product I
  have hle (z : I → Circle) :
      2 * a * (H z * F z * W z) ≤ F z^2 * W z + a^2 * W z := by
    rw [← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hp z)
    have hs : 2 * a * (H z * F z) ≤ (a * H z)^2 + F z^2 := by
      nlinarith [sq_nonneg (a * H z - F z)]
    have hu : (H z)^2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
    rw [mul_pow] at hs
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
  have hi := ((hf.pow 2).fun_mul hW).integrable_of_hasCompactSupport
    (μ := XY.product I) (.of_compactSpace _)
  have hj := (hW.const_mul (a^2)).integrable_of_hasCompactSupport
    (μ := XY.product I) (.of_compactSpace _)
  have hs := integral_mono ((((hh.fun_mul hf).fun_mul hW).const_mul _).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hi.add hj) hle
  rw [integral_const_mul, integral_add' hi hj, integral_const_mul, hw] at hs
  change 2 * a * a ≤ _ + a^2 * 1 at hs
  change a^2 ≤ _
  simp only [Pi.pow_apply] at hs
  nlinarith

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
