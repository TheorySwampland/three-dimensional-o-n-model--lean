module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointRotation
import NonzeroQFT.OSTensorPower
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! A rotation has no residual contact term. First test against products of
a pair and a remaining word, then use the uniform estimates to pass to
all Schwartz tests and iterate over collisions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (clusterTensor clusterTensor_apply clusterTensor_smul_left clusterTensor_add_left
    rotationTestCLM rotationTestCLM_apply hasCompactSupport_rotationTestCLM IsRealTensor)
open scoped Topology

variable {N : ℕ+} {ν : ℕ → ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {n : ℕ}

variable {f : Test 2 2}

theorem Joint.compact_pair_tensor (h : Joint ν a M)
    (l : Fin 2 → Fin N) (q : Fin n → Fin N) (hf : HasCompactSupport ⇑f)
    (g : Test 2 n) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1)
    (hg : M n q (rotationTestCLM Q hQ g) = M n q g) :
    Tendsto (fun s => contactDefect M (Fin.append l q) Q hQ (Fin.castAdd n 0)
      (Fin.castAdd n 1) s (clusterTensor f g 0)) atTop (𝓝 0) := by
  obtain ⟨_,_,hf'⟩ := nearPair_cut hf
  obtain ⟨_,_,hrot⟩ := nearPair_cut (hasCompactSupport_rotationTestCLM Q hQ hf)
  have hl := h.contact_tendsto hf' l q g
  have hu := h.contact_tendsto hrot l q (rotationTestCLM Q hQ g)
  have ht := (h.pair_rotation l hf Q hQ hd).mul_const (M n q g)
  have hv := (hu.sub hl).add ht
  rw [sub_zero,zero_mul,add_zero] at hv
  refine hv.congr' (Eventually.of_forall fun s => ?_)
  simp only [contactDefect_apply,pairCut_clusterTensor,rotate_clusterTensor,pairCut_rotate,
    clusterGap,hg]
  ring

theorem Joint.pairCut_bound (h : Joint ν a M)
    (l : Fin n → Fin N) (i j : Fin n) (s : ℕ) (f : Test 2 n) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B * ∏ k, decay (x k)) :
    ‖M n l (pairCut s i j f)‖ ≤ growthConstant * (n.factorial : ℝ)^2 * B :=
  h.decay_bound l _ hB fun x => (norm_pairCut_le _ _ _ _ _).trans (hf x)

theorem Joint.contactDefect_le (h : Joint ν a M)
    (l : Fin n → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (i j : Fin n) (s : ℕ) (f : Test 2 n) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ∀ x, ‖f x‖ ≤ B * ∏ k, decay (x k))
    (hr : ∀ x, ‖rotationTestCLM Q hQ f x‖ ≤ D * ∏ k, decay (x k)) :
    ‖contactDefect M l Q hQ i j s f‖ ≤ growthConstant * (n.factorial : ℝ)^2 * (D + B) := by
  rw [contactDefect_apply,pairCut_rotate,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (h.pairCut_bound l i j s _ hD hr)
    (h.pairCut_bound l i j s _ hB hf))

theorem Joint.pair_tensor (h : Joint ν a M)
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
    (fun t ht => h.compact_pair_tensor l q ht g Q hQ hd hg) f
  intro s t
  refine h.contactDefect_le (Fin.append l q) Q hQ _ _ s (clusterTensor t g 0)
    (mul_nonneg (growth_nonneg _ _) (growth_nonneg _ _))
    (mul_nonneg (growth_nonneg _ _) (growth_nonneg _ _)) (weighted_cluster_zero _ _) ?_
  rw [rotate_clusterTensor]
  exact weighted_cluster_zero _ _

theorem Joint.contact_front (h : Joint ν a M)
    (l : Fin (2+n) → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hd : Q.det = 1) (ih : ∀ (q : Fin n → Fin N) (g : Test 2 n),
      M n q (rotationTestCLM Q hQ g) = M n q g) (f : Test 2 (2+n)) :
    Tendsto (fun s => contactDefect M l Q hQ (Fin.castAdd n 0) (Fin.castAdd n 1) s f)
      atTop (𝓝 0) := by
  let U := contactDefect M l Q hQ (Fin.castAdd n 0) (Fin.castAdd n 1)
  have hu := ((tendsto_rotated_growth_zero (2+n) Q hQ).add
    (tendsto_growth_zero (2+n) ((2+n)*4))).const_mul (growthConstant * ((2+n).factorial:ℝ)^2)
  rw [zero_add,mul_zero] at hu
  refine linear_limit_zero_of_dense U hu (fun s t => h.contactDefect_le
    l Q hQ _ _ s t (growth_nonneg _ _) (growth_nonneg _ _) (weighted_joint_le t)
      (weighted_joint_le _)) (jointTensorDensity (2+n)) ?_ f
  intro t ht
  change t ∈ Submodule.span ℂ {t : Test 2 (2+n) | ∃ F, IsRealTensor F t} at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨_,ht⟩ := ht
    obtain ⟨t,g,rfl⟩ := realTensor_split_pair ht
    have ht' := h.pair_tensor (fun i => l (Fin.castAdd n i))
      (fun j => l (Fin.natAdd 2 j)) t g Q hQ hd (ih _ g)
    rw [Fin.append_castAdd_natAdd] at ht'
    exact ht'
  | zero => simpa only [map_zero] using tendsto_const_nhds
  | add f g _ _ hf hg => simpa only [map_add,add_zero] using hf.add hg
  | smul c f _ hf => simpa only [map_smul,smul_zero] using hf.const_smul c

theorem Joint.contact_reorder (h : Joint ν a M)
    (l : Fin n → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) (s : ℕ) (f : Test 2 n) :
    contactDefect M l Q hQ (π i) (π j) s f =
      contactDefect M (l ∘ π) Q hQ i j s (reorderTest π f) := by
  have hp (x : Config 2 n) :
      pairCut s (π i) (π j) f x = pairCut s i j (reorderTest π f) (x ∘ π) := by
    simp [pairCut_apply,reorderTest_apply,Function.comp_def]
  rw [contactDefect_apply,contactDefect_apply]
  refine congrArg₂ (· - ·) (h.symmetric n l π _ _ ?_) (h.symmetric n l π _ _ hp)
  intro x
  rw [rotationTestCLM_apply,rotationTestCLM_apply]
  exact hp (fun k => Q.mulVec (x k))

theorem Joint.contact_any (h : Joint ν a M)
    (l : Fin (2+n) → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hd : Q.det = 1) (ih : ∀ (q : Fin n → Fin N) (g : Test 2 n),
      M n q (rotationTestCLM Q hQ g) = M n q g)
    {i j : Fin (2+n)} (hij : i ≠ j) (f : Test 2 (2+n)) :
    Tendsto (fun s => contactDefect M l Q hQ i j s f) atTop (𝓝 0) := by
  have h01 : Fin.castAdd n (0 : Fin 2) ≠ Fin.castAdd n 1 :=
    (Fin.castAdd_injective 2 n).ne (by decide)
  obtain ⟨π,rfl,rfl⟩ := permute_pair hij h01
  simp_rw [h.contact_reorder l Q hQ π]
  exact h.contact_front _ Q hQ hd ih _

theorem Joint.rotation_of_separated (h : Joint ν a M)
    (hsep : SeparatedRotations M) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hd : Q.det = 1) (n : ℕ) (l : Fin n → Fin N) (f : Test 2 n) :
    M n l (rotationTestCLM Q hQ f) = M n l f := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine SchwartzMap.dense_hasCompactSupport.induction
      (P := fun g : Test 2 n => M n l (rotationTestCLM Q hQ g) = M n l g) ?_
      (isClosed_eq ((M n l).continuous.comp (rotationTestCLM Q hQ).continuous)
        (M n l).continuous) f
    intro g hg
    refine rotation_of_contact_limit M l Q hQ (hsep n l Q hQ hd) ?_ g hg
    intro i j hij t
    have hn : 2 ≤ n := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact h.contact_any l Q hQ hd (ih k (by omega)) hij t

theorem Joint.proper_rotation (h : Joint ν a M)
    (hsep : SeparatedRotations M)
    (n : ℕ) (l : Fin n → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (hd : Q.det = 1) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun i => Q.mulVec (x i))) :
    M n l g = M n l f := by
  have hg : g = rotationTestCLM Q hQ f := SchwartzMap.ext hfg
  rw [hg,h.rotation_of_separated hsep Q hQ hd]

theorem Joint.os (h : Joint ν a M) {μ : FieldLaw N} (hm : RepresentsMoments μ M)
    (hsep : SeparatedRotations M) : IsOSMultiplet M :=
  ⟨hm.normalized, h.reality, h.growth, h.euclidean_of_rotation (h.proper_rotation hsep),
    h.positive, h.symmetric, h.cluster⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
