module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Integrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Polynomial

/-! # A common moment estimate for the report, its translate and their scaled difference -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open StatisticalMechanics.FixedCenter.Five

namespace Difference

variable {I : Type} [Fintype I] {ℓ F : ℝ}

open scoped ENNReal

variable {μ : Law} {a B : ℝ} {p : ℕ}
    {X Y Z : I × Fin 2 → Observable}

def magnitude (X : I × Fin 2 → Observable) : Observable :=
  fun σ => twelfth (fun j => X j σ)

private theorem magnitude_lp (ha : 0 < a) (hp : 1 ≤ p)
    (hX : ∀ j, Posterior.Controlled μ a B (X j)) :
    MemLp (magnitude X) p μ.toMeasure ∧
      lpNorm (magnitude X) p μ.toMeasure ≤ Fintype.card (I × Fin 2) * powerPrice a B p := by
  have hc (u) := signal_power (hX u) ha hp
  have h' := lpNorm_sum_le (s := Finset.univ) (fun u _ => (hc u).1)
    (by exact_mod_cast hp : 1 ≤ (p : ℝ≥0∞))
  have hb := h'.trans (Finset.sum_le_sum fun u _ => (hc u).2)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
  have he : magnitude X = ∑ u, fun σ => X u σ ^ 12 := by
    funext σ
    rw [Finset.sum_apply]
    rfl
  refine ⟨memLp_finsetSum _ (fun u _ => (hc u).1), ?_⟩
  rw [he]
  exact hb

theorem majorant_lp (ha : 0 < a) (hB : 1 ≤ B) (hp : 1 ≤ p) (hF : 0 ≤ F)
    (hX : ∀ j, Posterior.Controlled μ a B (X j))
    (hY : ∀ j, Posterior.Controlled μ a B (Y j))
    (hZ : ∀ j, Posterior.Controlled μ a B (Z j))
    {f : Observable} (hm : Measurable f)
    (hb : ∀ σ, ‖f σ‖ ≤ F * (1 + Fintype.card (I × Fin 2) * noiseMoment +
      magnitude X σ + magnitude Y σ + magnitude Z σ)) :
    MemLp f p μ.toMeasure ∧ lpNorm f p μ.toMeasure ≤
      F * (3 * dimension I * (1 + powerPrice a B p + noiseMoment)) := by
  let n := (Fintype.card (I × Fin 2) : ℝ)
  let A := fun _ : SpinConfiguration 2 => 1 + n * noiseMoment
  have hc : MemLp A p μ.toMeasure := memLp_const _
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hnoise := noiseMoment_nonneg
  have he : lpNorm A p μ.toMeasure = 1 + n * noiseMoment := by
    rw [lpNorm_const' (zero_lt_one.trans_le hp').ne' (by simp), Real.norm_eq_abs,
      abs_of_nonneg (by positivity), probReal_univ, Real.one_rpow, mul_one]
  obtain ⟨ix, bx⟩ := magnitude_lp ha hp hX
  obtain ⟨iy, by'⟩ := magnitude_lp ha hp hY
  obtain ⟨iz, bz⟩ := magnitude_lp ha hp hZ
  have hi := (((hc.add ix).add iy).add iz).const_smul F
  refine ⟨hi.mono' hm.aestronglyMeasurable (.of_forall hb), (lpNorm_mono_real hi hb).trans ?_⟩
  rw [lpNorm_const_smul, show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs, abs_of_nonneg hF]
  apply mul_le_mul_of_nonneg_left _ hF
  refine (lpNorm_add_le (g := magnitude Z) ((hc.add ix).add iy) hp').trans ?_
  refine (add_le_add ((lpNorm_add_le (g := magnitude Y) (hc.add ix) hp').trans
    (add_le_add ((lpNorm_add_le (g := magnitude X) hc hp').trans (add_le_add he.le bx)) by')) bz).trans ?_
  have ht := powerPrice_nonneg ha hB p
  change 1 + n * noiseMoment + n * _ + n * _ + n * _ ≤ 3 * (1 + n) * _
  linarith [mul_nonneg hn hnoise]

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
