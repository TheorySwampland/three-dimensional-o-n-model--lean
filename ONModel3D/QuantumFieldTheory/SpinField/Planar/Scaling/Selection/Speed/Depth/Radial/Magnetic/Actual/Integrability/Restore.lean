module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Reliable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Allowed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The restored multilinear row remains bounded on each
normalized test at the same loss as its samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Asymptotics Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Taylor (slow_add slow_const slow_pow slow_of_poly)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N i : ℕ} {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {F : ℕ → Row (Test.tests A) X} {R S : ℕ → ℕ}
    {f : ∀ s, (↥(box (R s)) → A) → ℝ} {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {C : ℝ}

open Window
open Reverse (normAt normAt_nonneg normAt_mono)
open Word.Arm (Sampling)

variable [MeasurableSpace A] [BorelSpace A] {z : ℕ → Letters A} {M d : ℕ}
    {u : ∀ k, Sampling X (k+1)}


def Rated (g : Filter ℕ) (z : ℕ → Letters A) (S : ℕ → ℕ)
    (F : ℕ → Row (Test.tests A) X) (k t b : ℕ) : Prop :=
  ∃ d : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ s in g, ∀ N ≤ S s, ∀ f : Reverse.Test A N, Allowed (z s) t b f →
    ‖(evaluate N f).compContinuousMultilinearMap ((F s).terms k)‖ ≤ C * (1+(N:ℝ))^d

theorem restore (u : ∀ k, Sampling X (k+1))
    (hp : Ray.priced g z G) (h : Reliable g z G) (n : ℕ) :
    ∃ b : ℕ, ∀ t : ℕ, ∀ k ≤ n, Rated g z S (fun s => Ray.row u (G s)) k t b := by
  obtain ⟨b,h⟩ := h.uniform n
  refine ⟨b,fun t k hk => ?_⟩
  cases k with
  | zero =>
    refine ⟨0,0,le_rfl,.of_forall fun s N _ f _ => ?_⟩
    rw [Row.zero]
    simp
    apply ContinuousMultilinearMap.ext
    intro v
    change evaluate N f 0 = 0
    exact map_zero _
  | succ k =>
    obtain ⟨_,d,C,hC,h⟩ := h t k (by omega)
    refine ⟨d,‖(u k).restore‖*C,mul_nonneg (norm_nonneg (u k).restore) hC,?_⟩
    filter_upwards [h,hp.unit k] with s h h₀ N hN f hf
    rw [Ray.terms _ _ h₀]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    change ‖Ray.restore (u k) (G s k) v ((Test.tests A).expand (box N) f)‖ ≤ _
    rw [Ray.restore_apply,Reverse.crop_local hN]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hb : ‖fun i => G s k ((u k).point i) (Reverse.lift hN f)‖ ≤ C*(1+(N:ℝ))^d := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      exact hf.bound (h _ ((u k).small i)) hN
    exact (mul_le_mul_of_nonneg_right ((u k).restore.le_opNorm_of_le hb)
      (by positivity : 0 ≤ ∏ i, ‖v i‖)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
