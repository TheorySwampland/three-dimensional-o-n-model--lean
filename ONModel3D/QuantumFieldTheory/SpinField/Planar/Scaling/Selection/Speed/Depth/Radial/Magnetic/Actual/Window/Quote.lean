module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Expansion
import Mathlib.Tactic.Ring

/-! The finite-panel remainders have arbitrarily high order
uniformly against one moving bounded test on a slowly growing cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Asymptotics Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Taylor (slow_add slow_const slow_pow slow_of_poly)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N i : ℕ} {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {F : ℕ → Row (Test.tests A) X} {R S : ℕ → ℕ}
    {f : ∀ s, (↥(box (R s)) → A) → ℝ} {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {C : ℝ}

open Meet.Green (observe_jet)

theorem quote_test (ha : PositiveScale l a) {v : ℕ → ℤ → X} {d : ℕ → ℤ → Test.Dual A}
    (h : Row.Estimates l a F v d) (i : Position l a)
    (hR : Slow l a (fun s => (R s:ℝ))) (hf : ∀ᶠ s in l, ∀ x, |f s x| ≤ 1) (m : ℕ) :
    ∃ k ≥ m, (fun s => evaluate (R s) (f s) (d s (i.val s)) -
      jet (functional F (fun t => move (i.val t) t) R f) k (fun t => v t (i.val t)) s)
        =O[l] rate a (m+1/2) := by
  obtain ⟨k,hk,j,C,_,ht⟩ := h i (m+1)
  refine ⟨k,by omega,?_⟩
  have hu := (rate_power ha (m+1)).mul (cost ha hR j C (1/2) (by norm_num))
  refine IsBigO.trans ?_ (hu.congr_right fun s => ?_)
  · refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [ht,hf] with s ht hf
    rw [functional,observe_jet,← map_sub]
    refine (eval_bound ht hf).trans_eq ?_
    ring
  rw [rate_mul,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
