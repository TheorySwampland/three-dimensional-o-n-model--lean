module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Mesh
import NonzeroQFT.OSTensorPower
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Once the pair distributions agree, the contact of any pair in a
longer word cancels between the two limits. The remaining variables
are unrestricted, including at intersections of several diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate

open Critical Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (clusterTensor clusterTensor_add_left clusterTensor_smul_left IsRealTensor)
open scoped Topology

variable {M N : MomentFamily 2} {n : ℕ}

def cutDiff (M N : MomentFamily 2) (l : Fin n → Fin 2) (i j : Fin n) (s : ℕ) :
    Test 2 n →ₗ[ℂ] ℂ :=
  ((M n l - N n l).comp (pairCut s i j)).toLinearMap

theorem cutDiff_apply (M N : MomentFamily 2) (l : Fin n → Fin 2) (i j : Fin n) (s : ℕ)
    (f : Test 2 n) :
    cutDiff M N l i j s f = M n l (pairCut s i j f) - N n l (pairCut s i j f) := rfl

variable (hm : FromMesh M) (hn : FromMesh N)

include hm hn

private theorem uniform (k : ℕ) :
    ∃ C : ℝ, ∀ (l : Fin k → Fin 2) (i j : Fin k) (s : ℕ) (f : Test 2 k) (B : ℝ),
      0 ≤ B → (∀ x, ‖f x‖ ≤ B * ∏ t, decay (x t)) → ‖cutDiff M N l i j s f‖ ≤ C * B := by
  obtain ⟨A, hA⟩ := hm.uniform k
  obtain ⟨D, hD⟩ := hn.uniform k
  refine ⟨A + D, fun l i j s f B hB hf => ?_⟩
  rw [cutDiff_apply, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hA l i j s f B hB hf) (hD l i j s f B hB hf))

variable (he : ∀ (l : Fin 2 → Fin 2) (f : Test 2 2), M 2 l f = N 2 l f)
    (ih : ∀ (q : Fin n → Fin 2) (g : Test 2 n), M n q g = N n q g)

include he ih

private theorem compact_pair (l : Fin 2 → Fin 2) (q : Fin n → Fin 2) {f : Test 2 2}
    (hf : HasCompactSupport ⇑f) (g : Test 2 n) :
    Tendsto (fun s => cutDiff M N (Fin.append l q) (Fin.castAdd n 0)
      (Fin.castAdd n 1) s (clusterTensor f g 0)) atTop (𝓝 0) := by
  have ht := (hm.gap l q hf g).sub (hn.gap l q hf g)
  simpa only [cutDiff_apply, pairCut_clusterTensor, clusterGap, he, ih, sub_sub_sub_cancel_right,
    sub_zero] using! ht

private theorem tensor (l : Fin 2 → Fin 2) (q : Fin n → Fin 2) (f : Test 2 2) (g : Test 2 n) :
    Tendsto (fun s => cutDiff M N (Fin.append l q) (Fin.castAdd n 0)
      (Fin.castAdd n 1) s (clusterTensor f g 0)) atTop (𝓝 0) := by
  let T : Test 2 2 →ₗ[ℂ] Test 2 (2+n) :=
    ⟨⟨fun t => clusterTensor t g 0, fun _ _ => clusterTensor_add_left _ _ _ _⟩,
      fun _ _ => clusterTensor_smul_left _ _ _ _⟩
  let U (s) := (cutDiff M N (Fin.append l q) (Fin.castAdd n 0) (Fin.castAdd n 1) s).comp T
  obtain ⟨C, hC⟩ := uniform hm hn (2+n)
  have ht := ((tendsto_growth_zero 2 (2*4)).mul_const (growthSeminorm (n*4) g)).const_mul C
  rw [zero_mul, mul_zero] at ht
  refine linear_limit_zero_of_dense U ht ?_ SchwartzMap.dense_hasCompactSupport
    (fun t ht => compact_pair hm hn he ih l q ht g) f
  intro s t
  exact hC _ _ _ s (clusterTensor t g 0) _
    (mul_nonneg (growth_nonneg _ _) (growth_nonneg _ _)) (weighted_cluster_zero _ _)

private theorem front (l : Fin (2+n) → Fin 2) (f : Test 2 (2+n)) :
    Tendsto (fun s => cutDiff M N l (Fin.castAdd n 0) (Fin.castAdd n 1) s f)
      atTop (𝓝 0) := by
  let U := cutDiff M N l (Fin.castAdd n 0) (Fin.castAdd n 1)
  obtain ⟨C,hC⟩ := uniform hm hn (2+n)
  have ht := (tendsto_growth_zero (2+n) ((2+n)*4)).const_mul C
  rw [mul_zero] at ht
  refine linear_limit_zero_of_dense U ht
    (fun s t => hC _ _ _ s t _ (growth_nonneg _ _) (weighted_joint_le _))
    (jointTensorDensity (2+n)) ?_ f
  intro t ht
  change t ∈ Submodule.span ℂ {t : Test 2 (2+n) | ∃ F, IsRealTensor F t} at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨_, ht⟩ := ht
    obtain ⟨t, g, rfl⟩ := realTensor_split_pair ht
    have ht' := tensor hm hn he ih (fun i => l (Fin.castAdd n i))
      (fun j => l (Fin.natAdd 2 j)) t g
    rw [Fin.append_castAdd_natAdd] at ht'
    exact ht'
  | zero => simpa only [map_zero] using tendsto_const_nhds
  | add f g _ _ hf hg => simpa only [map_add, add_zero] using hf.add hg
  | smul c f _ hf => simpa only [map_smul, smul_zero] using hf.const_smul c

theorem contact (l : Fin (2+n) → Fin 2) {i j : Fin (2+n)} (hij : i ≠ j)
    (f : Test 2 (2+n)) : Tendsto (fun s => cutDiff M N l i j s f) atTop (𝓝 0) := by
  have h01 : Fin.castAdd n (0 : Fin 2) ≠ Fin.castAdd n 1 :=
    (Fin.castAdd_injective 2 n).ne (by decide)
  obtain ⟨π, rfl, rfl⟩ := permute_pair hij h01
  refine (front hm hn he ih (l ∘ π) (reorderTest π f)).congr fun s => ?_
  rw [cutDiff_apply, cutDiff_apply, hm.reorder l π, hn.reorder l π]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate
end
