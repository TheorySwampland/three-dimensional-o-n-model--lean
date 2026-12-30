module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Posterior

/-! Use the coarse row or column bound according to the location of a test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Stage

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (Admissible payment payment_mono payment_add payment_sum payment_sum_le)
open scoped Classical

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ]
    [Nonempty U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V] {R' R L' L M' M : ℕ}
    {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R} {p : Letters U} {q : Letters V}
    {F : ∀ s, Word U s → ℝ} {G : ∀ s, Word V s → ℝ} {a C ε H E : ℝ}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {D B : ℝ} {i : Site}
    (s : Stage J T p F q G L' L M' M a C ε H E)
    (hξ : Admissible q (M*L^4) (2*R) (3*R+2*L) D ξ)

include s hξ

theorem right_test (t : Θ) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    payment ξ (fun y z => (T t y z).right f) ≤ D * J.Q.mean f := by
  have hq := J.posterior_nonneg s.positive hf
  rw [← J.posterior_sum s.positive]
  refine le_trans ?_ (hξ.right hq)
  exact payment_mono hξ.nonneg fun y z hy => (s.draw.right t y z (hξ.outer y z hy) f).le

theorem right_cost (hD : 0 ≤ D) (f : Θ → Ω → ℝ) (hf : ∀ t x, 0 ≤ f t x)
    (hb : ∀ t, J.Q.mean (f t) ≤ B) :
    cost J.θ T ξ (fun t _ w => f t w) ≤ D*B := by
  rw [cost_swap]
  exact J.θ.mean_le fun t =>
    (s.right_test hξ t (f t) (hf t)).trans (mul_le_mul_of_nonneg_left (hb t) hD)

omit hξ in
theorem self_test (t : Θ) (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ y, entries q (box (8*R)) y * (T t y y).left f ≤ J.Q.mean f + E := by
  have hc := s.draw.self t 1 zero_le_one f hf
  rw [one_mul] at hc
  rw [← J.posterior_sum s.positive]
  refine (sub_le_iff_le_add'.mp ?_)
  rw [← sum_sub_distrib]
  refine le_trans ?_ hc
  exact sum_le_sum fun y _ => by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (s.positive _ _).le

variable [MeasurableSingletonClass V]

theorem local_test (φ : Word V (8*R) → Word V (8*R) → ℝ) (f : Word V (8*R) → ℝ)
    (hf : ∀ v, 0 ≤ f v)
    (hl : (∃ i ∈ box (3*R+2*L), ∀ y z, Matches y z → ∀ v,
      slice i (M*L^4) y = slice i (M*L^4) v → φ y z = f v) ∨
      (∀ y z, Matches y z → φ y z = f z)) :
    payment ξ φ ≤ D * ∑ v, entries q (box (8*R)) v * f v := by
  rcases hl with ⟨i,hi,he⟩|he
  · have hl (x z : Word V (8*R)) (hs : ∀ j ∈ StatisticalMechanics.move i (box (M*L^4)),
        Carrier.extend x j = Carrier.extend z j) : f x = f z :=
      (he x x (matches_refl x) x rfl).symm.trans
        (he x x (matches_refl x) z (Thin.slice_congr hs))
    refine le_trans ?_ (hξ.left s.coarse hi (s.window hi) hf hl)
    exact payment_mono hξ.nonneg fun y z hy => (he y z (hξ.outer y z hy) y rfl).le
  refine le_trans ?_ (hξ.right hf)
  exact payment_mono hξ.nonneg fun y z hy => (he y z (hξ.outer y z hy)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Stage
end
