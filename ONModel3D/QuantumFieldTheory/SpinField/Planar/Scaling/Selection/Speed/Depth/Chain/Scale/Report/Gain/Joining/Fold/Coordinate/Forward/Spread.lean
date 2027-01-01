module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Nearby
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Spend

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Uniform bounds on the finite-box multilinear readings retain the polynomial dependence on the box radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Filter Finset Reference Meet Meet.Reading Real
open Shift.Scale (radius Bounded bounded_radius)
open scoped Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {a : ℕ → ℝ} {j : ℕ → ℕ}
    {U V : ℕ → FormalMultilinearSeries ℝ X X}
    {H : ℕ → Row (Test.tests A) X}

theorem payment {G : ℕ → ℝ} (h : Bounded l a G) (ha : PositiveScale l a) (M : ℕ) :
    ∃ p : ℕ, ∀ᶠ s in l, G s*a s^p ≤ a s^M := by
  obtain ⟨p,hp⟩ := h.spend ha M
  refine ⟨p,?_⟩
  filter_upwards [hp,ha.pos,ha.zero.eventually_le_const one_pos] with s hs hu hv
  exact hs.trans ((Lattice.accuracy hu (M+1)).trans (pow_le_pow_of_le_one hu.le hv (Nat.le_succ _)))

theorem price_tests (ha : PositiveScale l a) (hp : Window.Prices g H) (hj : Tendsto j l g)
    (d B : ℕ) :
    ∃ G, Bounded l a G ∧ ∀ᶠ s in l,
      ∀ n ≤ radius a B s, ∀ f : Reverse.Test A n, (∀ y, |f y| ≤ 1) →
      ‖(Window.evaluate n f).compContinuousMultilinearMap ((H (j s)).terms d)‖ ≤ G s := by
  obtain ⟨e,C,hC,ht⟩ := hp d
  have h₁ := Shift.Scale.constant ha zero_le_one
  have hb := (Shift.Scale.constant ha hC).mul ((h₁.add ((bounded_radius ha B).add h₁ ha) ha).pow e)
  refine ⟨_,hb,?_⟩
  filter_upwards [hj.eventually ht] with s hs n hn f hf
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  refine (Window.eval_bound (hs v) hf).trans ?_
  have h₀ : (1:ℝ) + ((n+1:ℕ):ℝ) ≤ 1 + ((radius a B s:ℝ) + 1) := by
    rw [Nat.cast_add,Nat.cast_one]
    gcongr
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) h₀ _) hC) (prod_nonneg fun _ _ => norm_nonneg _)

theorem spread (h : sheltered l a U) {d : ℕ} (c : Composition d) :
    ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 →
      ‖(U s).applyComposition c (fun _ => x)‖ ≤ exp (window a s) := by
  filter_upwards [eventually_all.mpr (fun i => h (c.blocksFun i))] with s hs x hx
  exact (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun i => hs i x hx

theorem difference (ha : PositiveScale l a) (h : nearby l a U V)
    {d : ℕ} (c : Composition d) (M : ℕ) :
    ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 →
      ‖(U s).applyComposition c (fun _ => x) - (V s).applyComposition c (fun _ => x)‖ ≤
        a s ^ M := by
  filter_upwards [eventually_all.mpr (fun i => h (c.blocksFun i) M),ha.pos] with s hs h₀ x hx
  exact (pi_norm_le_iff_of_nonneg (pow_nonneg h₀.le _)).mpr fun i => hs i x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end
