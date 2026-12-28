module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Centered

/-! # The microscopic tensor and its central divergence on both input laws -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open scoped ENNReal
open Displacement
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)

variable {ν μ : Law} {k p : ℕ} {ℓ M : ℝ}

theorem entry_lp (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hμ : Input ν (Net.reach ℓ M) μ) (i j : Fin 3) :
    let X := fun σ => Net.reading W ν H k ℓ M σ i j
    MemLp X p μ.toMeasure ∧
      lpNorm X p μ.toMeasure ≤ entryPrice W k p * ℓ⁻¹ ^ 3 * M ^ 24 := by
  let X := fun σ => Net.reading W ν H k ℓ M σ i j
  have ht : MemLp (shift 0 X) p μ.toMeasure ∧
      lpNorm (shift 0 X) p μ.toMeasure ≤ entryPrice W k p * ℓ⁻¹ ^ 3 * M ^ 24 :=
    entry_translate_lp hν W H hk hℓ hM hp (origin_mem 0) hμ i j
  rw [shift_zero] at ht
  exact ht

private theorem central_lp (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hμ : Input ν (Net.reach ℓ M + 1) μ) (i j : Fin 3) :
    let X := central i (fun σ => Net.reading W ν H k ℓ M σ i j)
    MemLp X p μ.toMeasure ∧
      lpNorm X p μ.toMeasure ≤ entryPrice W k p * ℓ⁻¹ ^ 3 * M ^ 24 := by
  let F := fun σ => Net.reading W ν H k ℓ M σ i j
  let C := entryPrice W k p * ℓ⁻¹ ^ 3 * M ^ 24
  have hf {u : Site} (hu : u ∈ box 1) : MemLp (shift u F) p μ.toMeasure ∧
      lpNorm (shift u F) p μ.toMeasure ≤ C :=
    entry_translate_lp hν W H hk hℓ hM hp hu hμ i j
  obtain ⟨hi, hb⟩ := hf (step_mem i)
  obtain ⟨hi', hb'⟩ := hf (negative_mem i)
  have ht := (lpNorm_sub_le (g := shift (-step i) F) hi
    (by exact_mod_cast hp : 1 ≤ (p : ℝ≥0∞))).trans (add_le_add hb hb')
  refine ⟨(hi.sub hi').const_smul (2 : ℝ)⁻¹, ?_⟩
  change lpNorm ((2 : ℝ)⁻¹ • (shift (step i) F - shift (-step i) F)) p μ.toMeasure ≤ C
  rw [lpNorm_const_smul, show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
  linarith

theorem divergence_lp (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hμ : Input ν (Net.reach ℓ M + 1) μ) (j : Fin 3) :
    let V := divergence (Net.reading W ν H k ℓ M) j
    MemLp V p μ.toMeasure ∧
      lpNorm V p μ.toMeasure ≤ 3 * entryPrice W k p * ℓ⁻¹ ^ 3 * M ^ 24 := by
  have hi (i) := central_lp hν W H hk hℓ hM hp hμ i j
  refine ⟨memLp_finsetSum' Finset.univ (fun i _ => (hi i).1), ?_⟩
  have hb := lpNorm_sum_le (s := Finset.univ) (fun i _ => (hi i).1)
    (by exact_mod_cast hp : 1 ≤ (p : ℝ≥0∞))
  refine (hb.trans (Finset.sum_le_sum fun i _ => (hi i).2)).trans_eq ?_
  simp [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
