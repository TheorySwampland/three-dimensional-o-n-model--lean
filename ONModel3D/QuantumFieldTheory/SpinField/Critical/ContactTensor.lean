module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairRotation

/-! First remove a contact cutoff from the rotation defect on a tensor
of a compact pair and an arbitrary remaining word. No separation of
the remaining variables from the pair is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (clusterTensor clusterTensor_apply rotationTestCLM rotationTestCLM_apply
    hasCompactSupport_rotationTestCLM)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}
  {n : ℕ} {f : Test 2 2}

theorem nearPair_cut (hf : HasCompactSupport ⇑f) :
    ∃ (R : ℕ) (D : ℝ), ∀ᶠ s in atTop, NearPair s R D (pairCut s 0 1 f) := by
  obtain ⟨r,hr⟩ := hf.isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := hf.exists_bound_of_continuousOn f.continuous.continuousOn
  refine ⟨⌈r⌉₊,|D|,?_⟩
  filter_upwards [eventually_gt_atTop 0] with s hs
  constructor
  · intro x
    refine (norm_pairCut_le _ _ _ _ _).trans ?_
    by_cases hx : f x = 0
    · rw [hx,norm_zero]
      exact abs_nonneg _
    exact (hD x (subset_tsupport f hx)).trans (le_abs_self _)
  · intro x hx
    rw [pairCut_apply] at hx
    exact (norm_le_pi_norm x 0).trans ((hr _ (subset_tsupport f (right_ne_zero_of_mul hx))).trans
      (Nat.le_ceil _))
  · intro x hx
    rw [pairCut_apply] at hx
    rw [dist_eq_norm]
    exact (radialWindow_support (left_ne_zero_of_mul hx)).trans
      (inv_anti₀ (by positivity) (le_add_of_nonneg_right zero_le_one))

def contactDefect (M : MomentFamily N) (l : Fin n → Fin N)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (i j : Fin n) (s : ℕ) :
    Test 2 n →ₗ[ℂ] ℂ :=
  (((M n l).comp (rotationTestCLM Q hQ) - M n l).comp (pairCut s i j)).toLinearMap

theorem contactDefect_apply (M : MomentFamily N) (l : Fin n → Fin N)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (i j : Fin n) (s : ℕ)
    (t : Test 2 n) :
    contactDefect M l Q hQ i j s t =
      M n l (rotationTestCLM Q hQ (pairCut s i j t)) - M n l (pairCut s i j t) := rfl

theorem pairCut_clusterTensor (s : ℕ) (f : Test 2 2) (g : Test 2 n) :
    pairCut s (Fin.castAdd n 0) (Fin.castAdd n 1) (clusterTensor f g 0) =
      clusterTensor (pairCut s 0 1 f) g 0 := by
  ext x
  simp only [pairCut_apply,clusterTensor_apply,mul_assoc]

theorem rotate_clusterTensor {m : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (f : Test 2 m) (g : Test 2 n) :
    rotationTestCLM Q hQ (clusterTensor f g 0) =
      clusterTensor (rotationTestCLM Q hQ f) (rotationTestCLM Q hQ g) 0 := by
  ext x
  simp only [rotationTestCLM_apply,clusterTensor_apply,sub_zero]

theorem JointConvergence.compact_pair_tensor (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (ha : Vanishing a)
    (l : Fin 2 → Fin N) (q : Fin n → Fin N) (hf : HasCompactSupport ⇑f)
    (g : Test 2 n) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1)
    (hg : M n q (rotationTestCLM Q hQ g) = M n q g) :
    Tendsto (fun s => contactDefect M (Fin.append l q) Q hQ (Fin.castAdd n 0)
      (Fin.castAdd n 1) s (clusterTensor f g 0)) atTop (𝓝 0) := by
  obtain ⟨_,_,hf'⟩ := nearPair_cut hf
  obtain ⟨_,_,hrot⟩ := nearPair_cut (hasCompactSupport_rotationTestCLM Q hQ hf)
  have hl := h.contact_tendsto hr hp he hs ha hf' l q g
  have hu := h.contact_tendsto hr hp he hs ha hrot l q (rotationTestCLM Q hQ g)
  have ht := (h.pair_rotation hr.stationary hs hp he ha l hf Q hQ hd).mul_const (M n q g)
  have hv := (hu.sub hl).add ht
  rw [sub_zero,zero_mul,add_zero] at hv
  refine hv.congr' (Eventually.of_forall fun s => ?_)
  simp only [contactDefect_apply,pairCut_clusterTensor,rotate_clusterTensor,pairCut_rotate,
    clusterGap,hg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
