module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translate the sampled estimates to multilinear estimates
before substitution of the moving detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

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


open Translate (place)
open Integrability (Allowed)
open Real (exp)
local notation "τ" => StatisticalMechanics.move

variable {b t B : ℕ} {L : ℕ → ℕ}

def Based (q : Letters A) (t b B L : ℕ) (f : Reverse.Test A N) : Prop :=
  f = 0 ∨ ∃ n ≤ room B L, ∃ v ∈ box (spread B L), ∃ (h : τ v (box n) ⊆ box N)
    (g : Reverse.Test A n), Allowed q t b g ∧ f = place h g

def Bound (l : Filter ℕ) (L : ℕ → ℕ) (z : ℕ → Letters A) (S : ℕ → ℕ)
    (F : ℕ → Row (Test.tests A) X) (k t b : ℕ) : Prop :=
  ∀ B : ℕ, ∀ δ > (0:ℝ), ∀ᶠ s in l, ∀ N ≤ S s, (N:ℝ) ≤ gain B (L s) →
    ∀ f : Reverse.Test A N, Based (z s) t b B (L s) f →
    ‖(evaluate N f).compContinuousMultilinearMap ((F s).terms k)‖ ≤ gain δ (L s)

theorem restore (u : ∀ k, Sampling X (k+1))
    (hp : Ray.priced l z G) (h : Located l L z G) (n : ℕ) :
    ∃ b : ℕ, ∀ t : ℕ, ∀ k ≤ n, Bound l L z S (fun s => Ray.row u (G s)) k t b := by
  obtain ⟨b,hb⟩ := h.uniform n
  refine ⟨b,fun t k hk B δ hδ => ?_⟩
  cases k with
  | zero =>
    refine .of_forall fun s N _ _ f _ => ?_
    rw [Row.zero]
    have h₀ : (evaluate N f).compContinuousMultilinearMap
        (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => X) (Test.Dual A)) = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      change evaluate N f 0 = 0
      exact map_zero _
    rw [h₀,norm_zero]
    exact (gain_pos ..).le
  | succ k =>
    filter_upwards [hb k (by omega) t B (δ/2) (half_pos hδ),hp.unit k,
      h.top.eventually (gain_later ‖(u k).restore‖ (half_lt_self hδ))]
      with s hs h₀ he N hN hm f hf
    rw [Ray.terms _ _ h₀]
    apply ContinuousMultilinearMap.opNorm_le_bound (gain_pos ..).le
    intro v
    change ‖Ray.restore (u k) (G s k) v ((Test.tests A).expand (box N) f)‖ ≤ _
    rw [Ray.restore_apply,Reverse.crop_local hN]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hδ' := (gain_pos (δ/2) (L s)).le
    have h₁ : ‖fun i => G s k ((u k).point i) (Reverse.lift hN f)‖ ≤ gain (δ/2) (L s) := by
      refine (pi_norm_le_iff_of_nonneg hδ').mpr fun i => ?_
      rw [Real.norm_eq_abs]
      rcases hf with rfl | ⟨n,hn,w,hw,h,g,hg,rfl⟩
      · simpa using hδ'
      exact hs _ ((u k).small i) _ hm _ hn _ hw h g hg hN
    exact mul_le_mul_of_nonneg_right (((u k).restore.le_opNorm_of_le h₁).trans he)
      (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
