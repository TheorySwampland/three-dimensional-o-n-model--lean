module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Join
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Stability
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Coordinate
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Magnetization

/-! The projection onto the coordinates outside the hidden plane and the
radius in that plane give the strictly positive edge weights of the
projected Gibbs identity in continuity/resample.md (4). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open scoped InnerProductSpace
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (pr exists_residual)
open Charge (spinProj spinProj_apply sum_residual discRadius)

variable {N : ℕ+} {i j : Fin N}

theorem sum_erase_pair_eq_inner (hij : i ≠ j) (s t : Spin N) :
    (∑ k ∈ (Finset.univ.erase i).erase j, s.val k * t.val k) =
      ⟪(spinProj i j s).val, (spinProj i j t).val⟫_ℝ := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have he := sum_residual hij (fun k => s.val k * t.val k)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj] at he
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, spinProj_apply]
  linarith only [he]

theorem norm_spinProj_sq_add (hij : i ≠ j) (s : Spin N) :
    ‖(spinProj i j s).val‖^2 + (s.val i)^2 + (s.val j)^2 = 1 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have he := real_inner_self_eq_norm_sq s.val
  rw [norm_eq_of_mem_sphere, one_pow, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj] at he
  simp only [star_trivial, sum_erase_pair_eq_inner hij, real_inner_self_eq_norm_sq] at he
  linarith only [he]

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem ae_coord_ne_zero (hg : IsGibbsState β ν) (i : Fin N) (x : Site) :
    ∀ᵐ σ ∂ν.toMeasure, (σ x).val i ≠ 0 := by
  simpa only [Amplitude.height_axis] using
    Replacement.gibbs_height_ne hg (Amplitude.axis i) x

theorem ae_norm_pr_sq_pos (hg : IsGibbsState β ν) (hN : 3 ≤ N.val) (i j : Fin N) (x : Site) :
    ∀ᵐ σ ∂ν.toMeasure, 0 < ‖(pr i j σ x).val‖^2 := by
  obtain ⟨k⟩ := exists_residual hN i j
  filter_upwards [ae_coord_ne_zero hg k.val x] with σ hσ
  refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
  intro he
  apply hσ
  change (pr i j σ x).val k = 0
  rw [he]
  rfl

theorem ae_discRadius_pr_pos (hg : IsGibbsState β ν) (hij : i ≠ j) (x : Site) :
    ∀ᵐ σ ∂ν.toMeasure, 0 < discRadius (pr i j σ x) := by
  filter_upwards [ae_coord_ne_zero hg i x] with σ hσ
  apply Real.sqrt_pos.mpr
  change 0 < 1 - ‖(spinProj i j (σ x)).val‖^2
  linarith only [norm_spinProj_sq_add hij (σ x), sq_pos_of_ne_zero hσ, sq_nonneg ((σ x).val j)]

theorem ae_weight_pos (hg : IsGibbsState β ν) (hN : 3 ≤ N.val) (hij : i ≠ j) (x y : Site) :
    ∀ᵐ σ ∂ν.toMeasure,
      0 < ‖(pr i j σ x).val‖^2 * discRadius (pr i j σ x) * discRadius (pr i j σ y) := by
  filter_upwards [ae_norm_pr_sq_pos hg hN i j x, ae_discRadius_pr_pos hg hij x,
    ae_discRadius_pr_pos hg hij y] with σ hq hx hy
  exact mul_pos (mul_pos hq hx) hy

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
