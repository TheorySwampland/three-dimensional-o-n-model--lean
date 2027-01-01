module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform prices on the moving finite cube against the input
moment selected by each detector coefficient. -/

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

open Reverse (normAt normAt_nonneg normAt_mono)
open Word.Arm (Sampling)

variable [MeasurableSpace A] [BorelSpace A] {z : ℕ → Letters A} {M d : ℕ}
    {u : ∀ k, Sampling X (k+1)}

def Quoted (g : Filter ℕ) (z : ℕ → Letters A) (S : ℕ → ℕ)
    (F : ℕ → Row (Test.tests A) X) (k M : ℕ) : Prop :=
  ∃ d : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ s in g, ∀ N ≤ S s, ∀ f : Reverse.Test A N,
    ‖(evaluate N f).compContinuousMultilinearMap ((F s).terms k)‖ ≤
      C * (1+(N:ℝ))^d * normAt (z s) M f

theorem Quoted.mono (h : Quoted g z S F k M) {j : ℕ} (hj : M ≤ j) :
    Quoted g z S F k j := by
  obtain ⟨d,C,hC,h⟩ := h
  refine ⟨d,C,hC,?_⟩
  filter_upwards [h] with s h N hN f
  exact (h N hN f).trans (mul_le_mul_of_nonneg_left (normAt_mono _ hj f) (by positivity))

theorem priced (u : ∀ k, Sampling X (k+1))
    (h : Ray.priced g z G) (k : ℕ) :
    ∃ M ≥ 2, Quoted g z S (fun s => Ray.row u (G s)) k M := by
  cases k with
  | zero =>
    refine ⟨2,le_rfl,0,0,le_rfl,.of_forall fun s N _ f => ?_⟩
    rw [Row.zero]
    simp
    apply ContinuousMultilinearMap.ext
    intro v
    change evaluate N f 0 = 0
    exact map_zero _
  | succ k =>
    obtain ⟨m,d,C,hC,h⟩ := h k
    refine ⟨max 2 m,le_max_left _ _,d,‖(u k).restore‖*C,
      mul_nonneg (norm_nonneg (u k).restore) hC,?_⟩
    filter_upwards [h] with s h N hN f
    have hf := normAt_nonneg (z s) (max 2 m) f
    have h₀ : Ray.unit (G s k) := fun _ hx => (h _ hx).zero
    rw [Ray.terms _ _ h₀]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    change ‖Ray.restore (u k) (G s k) v ((Test.tests A).expand (box N) f)‖ ≤ _
    rw [Ray.restore_apply,Reverse.crop_local hN]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hb : ‖fun i => G s k ((u k).point i) (Reverse.lift hN f)‖ ≤
        C*(1+(N:ℝ))^d*normAt (z s) (max 2 m) f := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      exact ((h _ ((u k).small i)).bound N hN f).trans
        (mul_le_mul_of_nonneg_left (normAt_mono _ (le_max_right _ _) _) (by positivity))
    exact (mul_le_mul_of_nonneg_right ((u k).restore.le_opNorm_of_le hb)
      (by positivity : 0 ≤ ∏ i, ‖v i‖)).trans_eq (by ring)

theorem moments (u : ∀ k, Sampling X (k+1))
    (h : Ray.priced g z G) (k : ℕ) :
    ∃ M ≥ 2, ∀ j ≤ k, Quoted g z S (fun s => Ray.row u (G s)) j M := by
  induction k with
  | zero =>
    obtain ⟨M,hM,hm⟩ := priced u h 0
    exact ⟨M,hM,fun j hj => Nat.eq_zero_of_le_zero hj ▸ hm⟩
  | succ k ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨m,_,hh⟩ := priced u h (k+1)
    refine ⟨max M m,hM.trans (le_max_left _ _),fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hl
    · exact hh.mono (le_max_right _ _)
    exact (hm j (Nat.le_of_lt_succ hl)).mono (le_max_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
