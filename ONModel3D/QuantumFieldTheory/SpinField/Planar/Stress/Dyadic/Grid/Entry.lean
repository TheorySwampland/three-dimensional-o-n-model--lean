module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedShift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Contraction

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Measurable

/-! # Moments of the stress tensor at a translated site -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

/-- Symmetric traceless test for one entry of the stress tensor. -/
def entry (i j : Fin 3) : Tensor :=
  (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1 : Tensor) -
    (if i = j then (1 / 3 : ℝ) else 0) • (1 : Tensor)

theorem entry_symmetric (i j : Fin 3) : (entry i j).IsSymm := by
  simp only [entry, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_one, add_comm]

theorem entry_trace (i j : Fin 3) : (entry i j).trace = 0 := by
  by_cases h : i = j
  · subst j
    norm_num [entry]
  · norm_num [entry, h, Ne.symm h]

theorem entry_bound (i j a b : Fin 3) : |entry i j a b| ≤ 2 := by
  simp only [entry, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs <;> norm_num

theorem contraction_entry {A : Tensor} (hA : A.IsSymm) (ht : A.trace = 0) (i j : Fin 3) :
    contraction (entry i j) A = A i j := by
  have he : contraction (entry i j) A = (1 / 2 : ℝ) *
      (contraction (Matrix.single i j 1) A + contraction (Matrix.single j i 1) A) -
      (if i = j then (1 / 3 : ℝ) else 0) * A.trace := by
    simp only [entry, contraction, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, sub_mul, add_mul, mul_assoc,
      Finset.sum_sub_distrib]
    simp [Matrix.trace, ite_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [he, contraction_single, contraction_single, ht, hA.apply i j]
  ring

variable {ν μ : Law} {ℓ M : ℝ} {p k s : ℕ} {u : Site}

theorem entry_raw (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (i j : Fin 3) (σ : SpinConfiguration 2) :
    Net.reading W ν H k ℓ M σ i j =
      Response.Root.raw ν ℓ M ((k : ℝ) ^ 3) (Net.law H) (Net.table W ν H k ℓ M)
        (fun ω => Response.Root.affine (entry i j) (Net.table W ν H k ℓ M ω)) σ := by
  have hs : (Net.reading W ν H k ℓ M σ).IsSymm := tensor_symmetric _ _
  have ht : (Net.reading W ν H k ℓ M σ).trace = 0 := tensor_trace _ _
  rw [← contraction_entry hs ht]
  exact Response.Root.contraction_net hν W H hk hℓ hM (entry_symmetric i j) (entry_trace i j) σ

def entryPrice (W : Window) (k p : ℕ) : ℝ :=
  (k : ℝ) ^ 3 * ((180 * 2) / 4096 * Response.Root.netPrice W k p)

theorem entryPrice_pos (W : Window) (hk : 4 ≤ (k : ℝ)) (p : ℕ) :
    0 < entryPrice W k p := by
  have hn := Response.Root.netPrice_pos W k p
  unfold entryPrice
  positivity

theorem entry_translate_lp (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hu : u ∈ box s) (hμ : Input ν (Net.reach ℓ M + s) μ)
    (i j : Fin 3) :
    let X := fun σ => Net.reading W ν H k ℓ M (moveSpin u σ) i j
    MemLp X p μ.toMeasure ∧
      lpNorm X p μ.toMeasure ≤ entryPrice W k p * ℓ⁻¹ ^ 3 * M ^ 24 := by
  have hf (ω) := Response.Root.bounded_affine
    (Net.regular_table W H hν hk hℓ M ω).center hM (by norm_num : (0 : ℝ) ≤ 2) (entry_bound i j)
  have hg := Response.Root.measurable_affine (Net.measurable_table W ν H k ℓ M) (entry i j)
  obtain ⟨hm, hb⟩ := Response.Root.raw_translate_lp hν W H hk hℓ hM
    (by norm_num : (0 : ℝ) ≤ 180 * 2) hf hg hp hu hμ
  simp only [entry_raw hν W H hk hℓ hM]
  exact ⟨hm, hb.trans_eq (by unfold entryPrice; ring)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
