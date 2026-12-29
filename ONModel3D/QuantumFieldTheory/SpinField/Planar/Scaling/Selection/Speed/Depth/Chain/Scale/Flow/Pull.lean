module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Exact
import Mathlib.Tactic.Ring

/-! Pull a terminal word through all private updates in one finite
test. Its bound is a probability bound, independent of the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow

open Critical MeasureTheory
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (combine extent)
open Recovery.Letter
open Gain.Private (differential differential_deriv)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m N : ℕ}

private theorem radius_extent_box (m N k : ℕ) :
    radius m N (k+1) = combine N (extent m k) := by
  have hcomm (a b : ℕ) : combine a b = combine b a := by
    unfold combine width
    ring
  induction k with
  | zero => exact hcomm m N
  | succ k ih => rw [radius,ih,extent,← Tree.combine_assoc,← Tree.combine_assoc,hcomm m N]

private theorem transition_word (K : Site → Word A m → Law A) (k : ℕ)
    (P : Site → Law A) (v : Word A N) :
    word ((Tree.push K)^[k+1] P) v =
      (Law.array fun i : ↥(box (combine N (extent m k))) => P i.val).mean
        (fun w => (Tree.transition (Tree.power K k) w).mass v) := by
  let Q : Sensor A 0 0 :=
    ⟨fun _ => P,fun _ _ => measurable_const,fun _ _ _ _ _ => rfl⟩
  let σ : SpinConfiguration 2 := Stress.Fixed.exterior 0
  have hw := Meet.Restart.one_weight (T := Tree.power K k) Q σ v
  change word ((Tree.iterate K Q k).output.read σ) v = _ at hw
  rw [Tree.iterate_read] at hw
  exact hw

theorem pull_word (K : Site → Word A m → Law A) (k : ℕ) (v : Word A N) :
    ∃ f : Word A (radius m N k) → ℝ, (∀ w, |f w| ≤ 1) ∧
      ∀ P : Site → Law A, word ((Tree.push K)^[k] P) v =
        (Law.array fun i : ↥(box (radius m N k)) => P i.val).mean f := by
  cases k with
  | zero =>
    simp only [radius,Function.iterate_zero_apply]
    refine ⟨fun w => if w = v then 1 else 0,fun w => ?_,fun P => ?_⟩
    · by_cases hw : w = v <;> simp [hw]
    · simp only [Law.mean,Law.array]
      rw [Finset.sum_eq_single v]
      · change (∏ i : ↥(box N), (P i.val).mass (v i)) = _
        rw [ite_eq_left rfl,mul_one]
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext i
        exact ⟨fun _ => @Finset.mem_univ _ _ i,fun _ => @Finset.mem_univ _ _ i⟩
      · intro w _ hw
        simp only [ite_eq_right hw,mul_zero]
      · intro hv
        exact (hv (Finset.mem_univ _)).elim
  | succ k =>
    rw [radius_extent_box m N k]
    refine ⟨fun w => (Tree.transition (Tree.power K k) w).mass v,fun w => ?_,
      fun P => transition_word K k P v⟩
    rw [abs_of_pos ((Tree.transition (Tree.power K k) w).positive v)]
    exact (Tree.transition (Tree.power K k) w).le_one v

theorem slope_pull (K : Site → Word A m → Law A) (k : ℕ) (v : Word A N)
    (f : Word A (radius m N k) → ℝ)
    (hf : ∀ P : Site → Law A, word ((Tree.push K)^[k] P) v =
      (Law.array fun i : ↥(box (radius m N k)) => P i.val).mean f)
    {p : ℝ → Site → Law A} {V : Site → A → ℝ} {x : ℝ}
    (hp : ∀ i a, HasDerivAt (fun s => (p s i).mass a) (V i a) x) :
    slope ((Tree.push K)^[k] (p x)) (drive K (p x) V k) v =
      differential (fun i : ↥(box (radius m N k)) => p x i.val) (fun i => V i.val) f := by
  have hl := slope_deriv K hp k v
  have hr := differential_deriv (fun s (i : ↥(box (radius m N k))) => p s i.val)
    (fun i => V i.val) f (fun i a => hp i.val a)
  simp_rw [hf] at hl
  exact hl.unique hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow
end
