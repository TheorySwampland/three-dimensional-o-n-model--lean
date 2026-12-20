module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactControl
import NonzeroQFT.OSTensorPower
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Extend the compact pair identity first in the two distinguished
variables and then by real tensor density in all variables. Both
extensions use uniform value estimates on the full Schwartz space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (clusterTensor clusterTensor_apply clusterTensor_smul_left clusterTensor_add_left
    rotationTestCLM IsRealTensor exists_realTensor)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)} {n : ℕ}

theorem JointConvergence.pair_tensor (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (ha : Vanishing a)
    (l : Fin 2 → Fin N) (q : Fin n → Fin N) (f : Test 2 2)
    (g : Test 2 n) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1)
    (hg : M n q (rotationTestCLM Q hQ g) = M n q g) :
    Tendsto (fun s => contactDefect M (Fin.append l q) Q hQ (Fin.castAdd n 0)
      (Fin.castAdd n 1) s (clusterTensor f g 0)) atTop (𝓝 0) := by
  let T : Test 2 2 →ₗ[ℂ] Test 2 (2+n) :=
    ⟨⟨fun t => clusterTensor t g 0,fun _ _ => clusterTensor_add_left _ _ _ _⟩,
      fun _ _ => clusterTensor_smul_left _ _ _ _⟩
  let U (s) := (contactDefect M (Fin.append l q) Q hQ (Fin.castAdd n 0)
    (Fin.castAdd n 1) s).comp T
  let B (t : Test 2 2) := growthSeminorm (2*4) t * growthSeminorm (n*4) g
  let D (t : Test 2 2) := growthSeminorm (2*4) (rotationTestCLM Q hQ t) *
    growthSeminorm (n*4) (rotationTestCLM Q hQ g)
  have hb : Tendsto B (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_growth_zero 2 (2*4)).mul_const (growthSeminorm (n*4) g)
  have hd' : Tendsto D (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_rotated_growth_zero 2 Q hQ).mul_const
      (growthSeminorm (n*4) (rotationTestCLM Q hQ g))
  have hu := (hd'.add hb).const_mul (growthConstant * ((2+n).factorial : ℝ)^2)
  rw [zero_add,mul_zero] at hu
  refine linear_limit_zero_of_dense U hu ?_ SchwartzMap.dense_hasCompactSupport
    (fun t ht => h.compact_pair_tensor hr hs hp he ha l q ht g Q hQ hd hg) f
  intro s t
  refine h.contactDefect_le hr.stationary hp he (Fin.append l q) Q hQ _ _ s (clusterTensor t g 0)
    (mul_nonneg (growth_nonneg _ _) (growth_nonneg _ _))
    (mul_nonneg (growth_nonneg _ _) (growth_nonneg _ _)) (weighted_cluster_zero _ _) ?_
  rw [rotate_clusterTensor]
  exact weighted_cluster_zero _ _

theorem realTensor_split_pair {t : Test 2 (2+n)} {F : Fin (2+n) → RealTest}
    (ht : IsRealTensor F t) : ∃ (f : Test 2 2) (g : Test 2 n), t = clusterTensor f g 0 := by
  obtain ⟨f,hf⟩ := exists_realTensor 2 (fun i => F (Fin.castAdd n i))
  obtain ⟨g,hg⟩ := exists_realTensor n (fun i => F (Fin.natAdd 2 i))
  refine ⟨f,g,SchwartzMap.ext fun x => ?_⟩
  rw [ht x,clusterTensor_apply,hf,hg,Fin.prod_univ_add,Complex.ofReal_mul]
  simp only [sub_zero]

theorem JointConvergence.contact_front (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (ha : Vanishing a)
    (l : Fin (2+n) → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hd : Q.det = 1) (ih : ∀ (q : Fin n → Fin N) (g : Test 2 n),
      M n q (rotationTestCLM Q hQ g) = M n q g) (f : Test 2 (2+n)) :
    Tendsto (fun s => contactDefect M l Q hQ (Fin.castAdd n 0) (Fin.castAdd n 1) s f)
      atTop (𝓝 0) := by
  let U := contactDefect M l Q hQ (Fin.castAdd n 0) (Fin.castAdd n 1)
  have hu := ((tendsto_rotated_growth_zero (2+n) Q hQ).add
    (tendsto_growth_zero (2+n) ((2+n)*4))).const_mul (growthConstant * ((2+n).factorial:ℝ)^2)
  rw [zero_add,mul_zero] at hu
  refine linear_limit_zero_of_dense U hu (fun s t => h.contactDefect_le hr.stationary hp he
    l Q hQ _ _ s t (growth_nonneg _ _) (growth_nonneg _ _) (weighted_joint_le t)
      (weighted_joint_le _)) (jointTensorDensity (2+n)) ?_ f
  intro t ht
  change t ∈ Submodule.span ℂ {t : Test 2 (2+n) | ∃ F, IsRealTensor F t} at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨_,ht⟩ := ht
    obtain ⟨t,g,rfl⟩ := realTensor_split_pair ht
    have ht' := h.pair_tensor hr hs hp he ha (fun i => l (Fin.castAdd n i))
      (fun j => l (Fin.natAdd 2 j)) t g Q hQ hd (ih _ g)
    rw [Fin.append_castAdd_natAdd] at ht'
    exact ht'
  | zero => simpa only [map_zero] using tendsto_const_nhds
  | add f g _ _ hf hg => simpa only [map_add,add_zero] using hf.add hg
  | smul c f _ hf => simpa only [map_smul,smul_zero] using hf.const_smul c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
