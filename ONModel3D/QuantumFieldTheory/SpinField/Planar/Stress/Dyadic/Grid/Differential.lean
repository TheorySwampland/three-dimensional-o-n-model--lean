module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedForward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Divergence

/-! # The extra lattice power in the local divergence estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open scoped ENNReal
open Displacement
open QFTInfra.LatticeMaximalCorrelation (shift incr)

variable {ν μ : Law} {k p : ℕ} {ℓ M : ℝ} {u : Site}

def differentialPrice (W : Window) (k p : ℕ) : ℝ :=
  6 * Net.capacity k * entryPrice W k p

theorem differentialPrice_pos (W : Window) (hk : 4 ≤ (k : ℝ)) (p : ℕ) :
    0 < differentialPrice W k p :=
  mul_pos (mul_pos (by norm_num) (Net.capacity_pos k)) (entryPrice_pos W hk p)

theorem entry_step_lp (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hu : u ∈ box 1) (hμ : Input ν (Net.reach ℓ M + 1) μ)
    (i j : Fin 3) :
    let X := incr u (fun σ => Net.reading W ν H k ℓ M σ i j)
    MemLp X p μ.toMeasure ∧
      lpNorm X p μ.toMeasure ≤ differentialPrice W k p * ℓ⁻¹ ^ 4 * M ^ 27 := by
  have hf (ω) := Response.Root.bounded_affine
    (Net.regular_table W H hν hk hℓ M ω).center hM (by norm_num : (0 : ℝ) ≤ 2) (entry_bound i j)
  have hg := Response.Root.measurable_affine (Net.measurable_table W ν H k ℓ M) (entry i j)
  obtain ⟨hm, hb⟩ := Response.Root.raw_step_lp hν W H hk hℓ hM
    (by norm_num : (0 : ℝ) ≤ 180 * 2) hf hg hp hu hμ
  simp only [entry_raw hν W H hk hℓ hM]
  exact ⟨hm, hb.trans_eq (by unfold differentialPrice entryPrice; ring)⟩

theorem central_entry_lp (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hμ : Input ν (Net.reach ℓ M + 1) μ) (i j : Fin 3) :
    let X := central i (fun σ => Net.reading W ν H k ℓ M σ i j)
    MemLp X p μ.toMeasure ∧
      lpNorm X p μ.toMeasure ≤ differentialPrice W k p * ℓ⁻¹ ^ 4 * M ^ 27 := by
  let F := fun σ => Net.reading W ν H k ℓ M σ i j
  let C := differentialPrice W k p * ℓ⁻¹ ^ 4 * M ^ 27
  have hf {v : Site} (hv : v ∈ box 1) : MemLp (incr v F) p μ.toMeasure ∧
      lpNorm (incr v F) p μ.toMeasure ≤ C :=
    entry_step_lp hν W H hk hℓ hM hp hv hμ i j
  obtain ⟨hi, hb⟩ := hf (step_mem i)
  obtain ⟨hi', hb'⟩ := hf (negative_mem i)
  have ht := (lpNorm_sub_le (g := incr (-step i) F) hi
    (by exact_mod_cast hp : 1 ≤ (p : ℝ≥0∞))).trans (add_le_add hb hb')
  have he : central i F = (2 : ℝ)⁻¹ • (incr (step i) F - incr (-step i) F) := by
    rw [central, incr, incr, sub_sub_sub_cancel_right]
  change MemLp (central i F) p μ.toMeasure ∧ lpNorm (central i F) p μ.toMeasure ≤ C
  rw [he]
  refine ⟨(hi.sub hi').const_smul _, ?_⟩
  rw [lpNorm_const_smul, show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
  linarith

theorem divergence_gain (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hμ : Input ν (Net.reach ℓ M + 1) μ) (j : Fin 3) :
    let V := divergence (Net.reading W ν H k ℓ M) j
    MemLp V p μ.toMeasure ∧
      lpNorm V p μ.toMeasure ≤ 3 * differentialPrice W k p * ℓ⁻¹ ^ 4 * M ^ 27 := by
  have hi (i) := central_entry_lp hν W H hk hℓ hM hp hμ i j
  refine ⟨memLp_finsetSum' Finset.univ (fun i _ => (hi i).1), ?_⟩
  have hb := lpNorm_sum_le (s := Finset.univ) (fun i _ => (hi i).1)
    (by exact_mod_cast hp : 1 ≤ (p : ℝ≥0∞))
  refine (hb.trans (Finset.sum_le_sum fun i _ => (hi i).2)).trans_eq ?_
  simp [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
