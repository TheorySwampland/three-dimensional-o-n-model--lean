module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region
public import UniqueCFT.Entropy.PlaneRestriction

/-! The conditional lift intertwines operators on the retained core and
commutes with multiplication by a retained digit table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer

open Matrix Finset UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open scoped Matrix.Norms.L2Operator Classical Kronecker

variable {α : Type} [DecidableEq α] {s Y W D : Finset α}

def read (hs : s ⊆ D) (f : Pattern s → ℝ) (v : EuclideanSpace ℂ (Pattern D)) :
    EuclideanSpace ℂ (Pattern D) :=
  WithLp.toLp 2 fun w => (f (Wave.restrictBits hs w) : ℂ) * v w

theorem read_dist (hs : s ⊆ D) (f : Pattern s → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ w, |f w| ≤ C) (u v : EuclideanSpace ℂ (Pattern D)) :
    ‖read hs f u - read hs f v‖ ≤ C * ‖u-v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine sum_le_sum fun w _ => ?_
  change ‖(f (Wave.restrictBits hs w) : ℂ) * u w -
    (f (Wave.restrictBits hs w) : ℂ) * v w‖^2 ≤ C^2 * ‖u w-v w‖^2
  rw [← mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf _) 2) (sq_nonneg _)

/-- Move the retained word and exterior word back to the full record. -/
def flat (hW : W ⊆ D) :
    Wave.Space (Pattern W) (Pattern (D \ W)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Pattern D) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Mutual.subsetSplit hW).symm

def retainedLift (hW : W ⊆ D)
    (q : Pattern (W \ Y) → Pattern (D \ W) → ℝ) (v : EuclideanSpace ℂ (Pattern W)) :
    EuclideanSpace ℂ (Pattern D) :=
  flat hW (lift (Wave.rest Y) q v)

theorem retainedLift_dist (hW : W ⊆ D)
    (q : Pattern (W \ Y) → Pattern (D \ W) → ℝ)
    (hq : ∀ z x, 0 ≤ q z x) (hs : ∀ z, ∑ x, q z x = 1)
    (u v : EuclideanSpace ℂ (Pattern W)) :
    ‖retainedLift hW q u - retainedLift hW q v‖ = ‖u-v‖ := by
  simp only [retainedLift,← map_sub,(flat hW).norm_map,lift_dist _ _ hq hs]

set_option maxHeartbeats 1200000 in
theorem retainedLift_action (hY : Y ⊆ W) (hW : W ⊆ D)
    (q : Pattern (W \ Y) → Pattern (D \ W) → ℝ)
    (T : Matrix (Pattern Y) (Pattern Y) ℂ) (v : EuclideanSpace ℂ (Pattern W)) :
    Wave.onRegion (hY.trans hW) T (retainedLift hW q v) =
      retainedLift hW q (Wave.onRegion hY T v) := by
  let M : Matrix (Pattern W) (Pattern W) ℂ := Matrix.of fun p r =>
    T (Wave.restrictBits hY p) (Wave.restrictBits hY r) *
      (1 : Matrix (Pattern (W \ Y)) (Pattern (W \ Y)) ℂ) (Wave.rest Y p) (Wave.rest Y r)
  have hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M = Wave.onRegion hY T := rfl
  have hz (p r : Pattern W) (h : Wave.rest Y p ≠ Wave.rest Y r) : M p r = 0 := by
    simp only [M,Matrix.of_apply,Matrix.one_apply_ne h,mul_zero]
  have hc₁ : (flat hW).conjStarAlgEquiv (Wave.rows (Pattern (D \ W)) M) =
      Wave.onRegion hW M :=
    Wave.conjugate_reindex (Mutual.subsetSplit hW)
      (M ⊗ₖ (1 : Matrix (Pattern (D \ W)) (Pattern (D \ W)) ℂ))
  have hinv : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Pattern W)).symm
      (Wave.onRegion hY T) = M :=
    (congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Pattern W)).symm hM.symm).trans
      (StarAlgEquiv.symm_apply_apply _ M)
  have hc := hc₁.trans ((congrArg (Wave.onRegion hW) hinv.symm).trans (Edge.onRegion_trans hY hW T))
  change Wave.onRegion (hY.trans hW) T (flat hW (lift (Wave.rest Y) q v)) =
    flat hW (lift (Wave.rest Y) q (Wave.onRegion hY T v))
  calc
    _ = (flat hW).conjStarAlgEquiv (Wave.rows (Pattern (D \ W)) M)
        (flat hW (lift (Wave.rest Y) q v)) := by rw [hc]
    _ = flat hW (Wave.rows (Pattern (D \ W)) M (lift (Wave.rest Y) q v)) := by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
    _ = _ := by rw [lift_action (Wave.rest Y) q M hz,hM]

theorem retainedLift_read (hW : W ⊆ D) (hs : s ⊆ W)
    (q : Pattern (W \ Y) → Pattern (D \ W) → ℝ)
    (f : Pattern s → ℝ) (v : EuclideanSpace ℂ (Pattern W)) :
    read (hs.trans hW) f (retainedLift hW q v) =
      retainedLift hW q (read hs f v) := by
  let e := Mutual.subsetSplit hW
  ext w
  change (f (Wave.restrictBits (hs.trans hW) w) : ℂ) *
      (v (e w).1 * (Real.sqrt (q (Wave.rest Y (e w).1) (e w).2) : ℂ)) =
    ((f (Wave.restrictBits hs (e w).1) : ℂ) * v (e w).1) *
      (Real.sqrt (q (Wave.rest Y (e w).1) (e w).2) : ℂ)
  rw [show Wave.restrictBits hs (e w).1 = Wave.restrictBits (hs.trans hW) w from rfl,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer
end
