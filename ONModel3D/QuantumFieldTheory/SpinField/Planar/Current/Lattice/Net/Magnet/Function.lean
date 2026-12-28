module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Prediction.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Region

/-!
# A finite net of smoothed functions

Smoothing by one absolutely continuous noise gives all functions bounded
by one a common modulus of continuity. On a fixed ball finitely many of
them approximate all others. A test with values in the spin space is the
sum of its two components.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed.Gap
open Report (smooth_test)
open Recovery.Prediction
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology

variable {m : ℕ} {noise : ProbabilityMeasure ℝ} {ρ δ : ℝ}


/-- Finitely many functions approximate all smoothed functions on a ball. -/
theorem smooth_net (hn : noise.toMeasure ≪ volume) (m : ℕ) (ρ : ℝ) (hδ : 0 < δ) :
    ∃ P : Finset ((Fin m → ℝ) → ℝ), (∀ p ∈ P, Report.Test p 1) ∧ ∀ q, Report.Test q 1 → ∃ p ∈ P,
      ∀ v : Fin m → ℝ, ‖v‖ ≤ ρ → |Report.smooth noise q v - Report.smooth noise p v| ≤ δ := by
  classical
  obtain ⟨B, hB, hmod⟩ := modulus hn m (by positivity : 0 < δ / 8)
  let e := δ / 8 / B / (m + 1)
  have he : 0 < e := by positivity
  obtain ⟨T, -, hT, hcov⟩ := (isCompact_closedBall (0 : Fin m → ℝ) ρ).finite_cover_balls he
  have : Fintype T := hT.fintype
  let read (q : (Fin m → ℝ) → ℝ) : T → ℝ := fun x => Report.smooth noise q x.val
  let A : Set (T → ℝ) := {u | ∃ q, Report.Test q 1 ∧ u = read q}
  have hA : TotallyBounded A := by
    refine (isCompact_closedBall (0 : T → ℝ) 1).totallyBounded.subset ?_
    rintro u ⟨q, hq, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun x => (Real.norm_eq_abs _).trans_le ((smooth_test noise hq).2 x.val)
  obtain ⟨Y, hYA, hY, hYc⟩ := Metric.finite_approx_of_totallyBounded hA (δ / 4) (by positivity)
  choose g hg using fun y : Y => hYA y.property
  have : Fintype Y := hY.fintype
  refine ⟨Finset.univ.image g, fun p hp => ?_, fun q hq => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hp
    exact (hg y).1
  · obtain ⟨y, hy, hdist⟩ := Set.mem_iUnion₂.mp (hYc ⟨q, hq, rfl⟩)
    refine ⟨g ⟨y, hy⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun v hv => ?_⟩
    obtain ⟨x, hx, hvx⟩ := Set.mem_iUnion₂.mp (hcov (mem_closedBall_zero_iff.mpr hv))
    have hmove {f : (Fin m → ℝ) → ℝ} (hf : Report.Test f 1) :
        |Report.smooth noise f v - Report.smooth noise f x| ≤ δ / 4 := by
      refine (hmod f hf v x).trans ?_
      have h₁ : ∑ i, cost (v i) (x i) ≤ m * e := by
        refine (Finset.sum_le_card_nsmul _ _ e fun i _ => ?_).trans_eq (by
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        refine (min_le_right _ _).trans ?_
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist v x i).trans (Metric.mem_ball.mp hvx).le
      have h₂ : B * (((m : ℝ) + 1) * e) = δ / 8 := by
        simp only [e]
        field_simp
      have h₃ : B * ∑ i, cost (v i) (x i) ≤ δ / 8 := by
        rw [← h₂]
        refine mul_le_mul_of_nonneg_left (h₁.trans ?_) hB.le
        exact mul_le_mul_of_nonneg_right (by linarith only) he.le
      linarith only [h₃]
    have h₁ := hmove hq
    have h₂ := hmove (hg ⟨y, hy⟩).1
    have h₃ : |Report.smooth noise q x - Report.smooth noise (g ⟨y, hy⟩) x| ≤ δ / 4 := by
      have h₄ := (dist_le_pi_dist (read q) y ⟨x, hx⟩).trans (Metric.mem_ball.mp hdist).le
      rw [Real.dist_eq, show y ⟨x, hx⟩ = read (g ⟨y, hy⟩) ⟨x, hx⟩ from congrFun (hg ⟨y, hy⟩).2 ⟨x, hx⟩]
        at h₄
      exact h₄
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor
    · linarith only [h₁.1, h₂.2, h₃.1, hδ]
    · linarith only [h₁.2, h₂.1, h₃.2, hδ]

/-- One component of a test. -/
@[expose] def split (f : SpinTest 2) (c : Fin 2) : RealTest :=
  SchwartzMap.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) c : SpinSpace 2 →L[ℝ] ℝ) f

theorem split_apply (f : SpinTest 2) (c : Fin 2) (x : Point 2) : split f c x = f x c := rfl

theorem split_support {f : SpinTest 2} (hf : HasCompactSupport ⇑f) (c : Fin 2) :
    HasCompactSupport ⇑(split f c) ∧ tsupport ⇑(split f c) ⊆ tsupport ⇑f := by
  have hle : Function.support ⇑(split f c) ⊆ Function.support ⇑f := fun x hx h0 => hx (by
    rw [split_apply, h0]
    rfl)
  exact ⟨hf.mono hle, closure_mono hle⟩

theorem split_sum (f : SpinTest 2) :
    f = ∑ c : Fin 2, componentTest (N := 2) c (split f c) := by
  rw [Fin.sum_univ_two]
  refine SchwartzMap.ext fun x => ?_
  refine PiLp.ext ?_
  change ∀ i : Fin 2, f x i = f x 0 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) i +
    f x 1 * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) i
  intro i
  fin_cases i
  · change f x 0 = f x 0 * Pi.single (M := fun _ : Fin 2 => ℝ) 0 1 0 +
      f x 1 * Pi.single (M := fun _ : Fin 2 => ℝ) 1 1 0
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_one, mul_zero, add_zero]
  · change f x 1 = f x 0 * Pi.single (M := fun _ : Fin 2 => ℝ) 0 1 1 +
      f x 1 * Pi.single (M := fun _ : Fin 2 => ℝ) 1 1 1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_one, mul_zero, zero_add]

/-- The components of finitely many tests as one block. -/
@[expose] def bundle (g : Fin m → SpinTest 2) : Block :=
  ⟨m * 2, fun k => (finProdFinEquiv.symm k).2, fun k => split (g (finProdFinEquiv.symm k).1)
    (finProdFinEquiv.symm k).2⟩

theorem bundle_sum (g : Fin m → SpinTest 2) (ω : Field 2) (i : Fin m) :
    ∑ c : Fin 2, ω ((bundle g).tests (finProdFinEquiv (i, c))) = ω (g i) := by
  conv_rhs => rw [split_sum (g i), map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change ω (componentTest (N := 2) (finProdFinEquiv.symm (finProdFinEquiv (i, c))).2
    (split (g (finProdFinEquiv.symm (finProdFinEquiv (i, c))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (i, c))).2)) = _
  rw [Equiv.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
