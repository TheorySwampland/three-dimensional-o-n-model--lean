module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Trial

/-! One price for ordinary finite volumes and finite volumes
with one exterior identification. The two endpoint tests are
both local instances of this family. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open NonGaussian.Bridge (freeGraph response_nonneg)
open Current.Twist.Row.Jump (mean)
open Ring.Patch (oneRoot)

variable {β K K' : ℝ} {N l i t : ℕ} {hb : 0 ≤ β}

structure Uniform (hb : 0 ≤ β) (K : ℝ) (N l t : ℕ) : Prop where
  ordinary : ∀ S, Test (freeGraph hb (box N)) id S β K l t
  identified : ∀ R : Finset ↥(box N), R.Nontrivial →
    ∀ S, Test (Ring.identify (freeGraph hb (box N)) (oneRoot R)) (oneRoot R) S β K l t

theorem Test.mono {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {π : ↥(box N) → I} {S : Finset I}
    (h : Test G π S β K l t) (hk : K ≤ K') :
    Test G π S β K' l t := by
  intro w p hp q hq hQ hc y hy u hu v hv hv' f hf hf' hcap
  exact (h w p hp q hq hQ hc y hy u hu v hv hv' f hf hf' hcap).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
      (div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) (Nat.cast_nonneg _))) hf.le)

theorem Uniform.mono (h : Uniform hb K N l t) (hk : K ≤ K') :
    Uniform hb K' N l t :=
  ⟨fun S => (h.ordinary S).mono hk,fun R hR S => (h.identified R hR S).mono hk⟩

theorem uniform_finite (hb : 0 ≤ β) (hl : 1 ≤ l) (N t : ℕ) :
    Uniform hb (((box (3*t)).card:ℝ) * Weak.level β t ^ 2) N l t :=
  ⟨fun S => test_finite _ _ S _ hl,fun _ _ S => test_finite _ _ S _ hl⟩

theorem Uniform.source (h : Uniform hb K N l (2^i)) : Source.Trial hb K N l i := by
  intro q z hc a b ha hb'
  have hs : ∀ x ∈ ({b} : Finset ↥(box N)), x.val-z ∉ box (l*2^i) := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hb'
  exact h.ordinary {b} z _ (ordinary_frame hb hs) q hc.nonneg hc.upper hc a ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
