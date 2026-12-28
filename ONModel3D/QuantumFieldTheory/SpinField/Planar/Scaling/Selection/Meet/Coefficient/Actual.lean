module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-! Simultaneous moving-window estimates for two operator series.
The reference law may use any common strong space. For each changed
law the full-support condition supplies all required samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient

open Reference Reading Clipping Green Trajectory Asymptotics Filter
open scoped Classical

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {N R : ι → ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℕ → ℕ → ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p q : ι → ℤ → Letters A} {b : ℕ} {K : Channel b A}
    {D : Reading.Tests A F} {C : ℝ}

theorem actual (hf : ∀ s i S x, 0 < entries (p s i) S x)
    (Q : ∀ s i, Sample D (q s i))
    (H : ∀ s i, (reports cubes Q p s i).Control (w 2) C)
    (ha : PositiveScale l a) (hr : Reports l a (reports cubes Q p) w)
    (i : Position l a)
    (hp : ∀ᶠ s in l, K.push (p s (i.val s-1)) = p s (i.val s) ∧
      K.push (q s (i.val s-1)) = q s (i.val s))
    (hq : ∀ᶠ s in l, K.push (p s (i.val s)) = p s (i.val s+1) ∧
      K.push (q s (i.val s)) = q s (i.val s+1))
    (h : ∀ s, K.support (cubes.box (N s)) ⊆ cubes.box (R s+1))
    (hw : ∀ k : ℕ, 2 ≤ k → ∃ D : ℕ, w k =O[atTop] (fun n => (n+1:ℝ)^D))
    {M : ℕ} (hR : (fun s => (R s:ℝ)) =O[l] fun s => window a s ^ M)
    (hN : Slow l a (fun s => (N s:ℝ))) (m : ℕ) :
    ∀ᶠ n in atTop,
      (fun s =>
        logError (Taylor.table _ (Q s (i.val s)).positive (cubes.box (R s+1)))
          (Taylor.kernel (h s)) (n+1)
          (Taylor.direction (p s (i.val s)) (q s (i.val s)) (cubes.box (R s+1)))
          (Taylor.direction (p s (i.val s+1)) (q s (i.val s+1)) (cubes.box (N s)))) =O[l]
          (fun s => a s ^ m) ∧
      (fun s =>
        lawError (Taylor.table _ (Q s (i.val s)).positive (cubes.box (R s+1)))
          (Taylor.kernel (h s)) (n+1)
          (Taylor.direction (p s (i.val s)) (q s (i.val s)) (cubes.box (R s+1)))
          ((corrected (laws Q) H s (i.val s)).comp (Correction.expand D (cubes.box (R s+1))))
          ((corrected (laws Q) H s (i.val s+1)).comp (Correction.expand D (cubes.box (N s))))) =O[l]
          fun s => a s ^ m := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let P := fun s j => Correction.Universal.sample (p s j) (hf s j)
  have hr₁ := Taylor.actual_window P Q ha hr i hp h hw hR (X := fun _ => 0)
    (Eventually.of_forall fun _ _ _ => by simp) (by decide : 0 < 2) (m*2)
  have hr₂ := Correction.uniform P Q H ha hr i hp hq h hw hR hN m
  filter_upwards [hr₁,hr₂] with n hn hn'
  constructor
  · have hb := hn.sqrt (ha.pos.mono fun _ hs => pow_nonneg hs.le _)
    refine IsBigO.trans ?_ (hb.congr' EventuallyEq.rfl ?_)
    · apply IsBigO.of_norm_eventuallyLE
      filter_upwards [hq] with s hs
      rw [Real.norm_of_nonneg (show 0 ≤ logError _ _ _ _ _ from Real.sqrt_nonneg _)]
      exact logError_bound (P s (i.val s)) (Q s (i.val s)) (h s) hs.1 hs.2 n
    filter_upwards [ha.pos] with s hs
    rw [pow_mul,Real.sqrt_sq (by positivity)]
  exact hn'.congr_left fun _ => (lawError_eq _ _ _ _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient
