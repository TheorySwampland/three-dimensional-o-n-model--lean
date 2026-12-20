module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import NonzeroQFT.ContactRotationGeometry
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A smooth radial cutoff of radius 1/(s+1). The squared Euclidean
length makes the cutoff invariant under every orthogonal matrix,
while the support bound uses the sup norm of the lattice coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter QFTInfra.Foundation Real
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationTestCLM rotationTestCLM_apply)
open scoped ContDiff Topology

def radialArgument (s : ℕ) (x : Point 2) : ℝ :=
  2 - 2 * (s+1:ℝ)^2 * ∑ i, (x i)^2

def radialWindow (s : ℕ) (x : Point 2) : ℂ := smoothTransition (radialArgument s x)

theorem radialArgument_smooth (s : ℕ) : ContDiff ℝ ∞ (radialArgument s) :=
  contDiff_const.sub (contDiff_const.mul
    (.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i).pow 2))

theorem radialWindow_smooth (s : ℕ) : ContDiff ℝ ∞ (radialWindow s) :=
  Complex.ofRealCLM.contDiff.comp (smoothTransition.contDiff.comp (radialArgument_smooth s))

theorem radialWindow_bound (s : ℕ) (x : Point 2) : ‖radialWindow s x‖ ≤ 1 := by
  rw [radialWindow,Complex.norm_real,Real.norm_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

theorem radialWindow_near_zero (s : ℕ) : ∀ᶠ x in 𝓝 (0 : Point 2), radialWindow s x = 1 := by
  have he : 1 < radialArgument s 0 := by norm_num [radialArgument]
  filter_upwards [((radialArgument_smooth s).continuous.tendsto 0).eventually
    (lt_mem_nhds he)] with x hx
  rw [radialWindow,smoothTransition.one_of_one_le hx.le,Complex.ofReal_one]

theorem radialWindow_support {s : ℕ} {x : Point 2} (hx : radialWindow s x ≠ 0) :
    ‖x‖ ≤ (s+1:ℝ)⁻¹ := by
  have hpos : 0 < radialArgument s x := by
    by_contra! h
    exact hx (by rw [radialWindow,smoothTransition.zero_of_nonpos h,Complex.ofReal_zero])
  unfold radialArgument at hpos
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,inv_pow,← one_div,le_div_iff₀ (by positivity)]
  have h := Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  linarith only [hpos,mul_le_mul_of_nonneg_left h (sq_nonneg ((s:ℝ)+1))]

theorem radialWindow_compact (s : ℕ) : HasCompactSupport (radialWindow s) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) ((s:ℝ)+1)⁻¹)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact radialWindow_support hx

theorem radialWindow_rotate (s : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (x : Point 2) : radialWindow s (Q.mulVec x) = radialWindow s x := by
  have he : ∑ i, (Q.mulVec x i)^2 = ∑ i, (x i)^2 := by
    simp only [sq]
    change dotProduct (Q.mulVec x) (Q.mulVec x) = dotProduct x x
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,hQ,Matrix.vecMul_one]
  simp only [radialWindow,radialArgument,he]

variable {n : ℕ}

def pairCut (s : ℕ) (i j : Fin n) : Test 2 n →L[ℂ] Test 2 n :=
  SchwartzMap.smulLeftCLM ℂ fun x : Config 2 n => radialWindow s (x j - x i)

theorem pairCut_apply (s : ℕ) (i j : Fin n) (f : Test 2 n) (x : Config 2 n) :
    pairCut s i j f x = radialWindow s (x j - x i) * f x := by
  let pr (k : Fin n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Point 2) k
  let L : Config 2 n →L[ℝ] Point 2 := pr j - pr i
  have ht := ((radialWindow_compact s).hasTemperateGrowth
    (radialWindow_smooth s)).comp L.hasTemperateGrowth
  exact SchwartzMap.smulLeftCLM_apply_apply ht f x

theorem norm_pairCut_le (s : ℕ) (i j : Fin n) (f : Test 2 n) (x : Config 2 n) :
    ‖pairCut s i j f x‖ ≤ ‖f x‖ := by
  rw [pairCut_apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (radialWindow_bound s _)

theorem pairCut_rotate (s : ℕ) (i j : Fin n) (f : Test 2 n) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) :
    rotationTestCLM Q hQ (pairCut s i j f) = pairCut s i j (rotationTestCLM Q hQ f) := by
  ext x
  simp only [rotationTestCLM_apply,pairCut_apply,← Matrix.mulVec_sub,radialWindow_rotate s Q hQ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
