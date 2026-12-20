module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A single finite truncation for arbitrary labelled products and exact
covariances. This separates removal of a spatial cutoff at fixed mesh
from any later limiting argument in the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}
  {n : ℕ}

theorem tendsto_cutoff_product (hF : IsLatticeField (varianceUnit ν hg) F)
    (a : Spacing) (l : Fin n → Fin N) (f : Fin n → RealTest) :
    Tendsto (fun S => ∫ σ, ∏ j, cutoff ν a (l j) (f j) S σ ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, ∏ j, F a σ (componentTest (l j) (f j)) ∂ν.toMeasure)) := by
  let bound (j : Fin n) := ∑' x, ‖sampleCoeff ν a (f j) x‖
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∏ j, bound j)
    (Eventually.of_forall fun S =>
      (continuous_finsetProd _ fun j _ => continuous_cutoff ν a (l j) (f j) S).aestronglyMeasurable)
    (Eventually.of_forall fun S => Eventually.of_forall fun σ => ?_) (integrable_const _)
    (Eventually.of_forall fun σ =>
      tendsto_finsetProd _ fun j _ => tendsto_cutoff hF a (l j) (f j) σ)
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun j _ => norm_cutoff_le ν a (l j) (f j) S σ)

theorem tendsto_cutoff_pair (hF : IsLatticeField (varianceUnit ν hg) F)
    (a : Spacing) (i : Fin N) (f g : RealTest) :
    Tendsto (fun S => ∫ σ, cutoff ν a i f S σ * cutoff ν a i g S σ ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, F a σ (componentTest i f) * F a σ (componentTest i g) ∂ν.toMeasure)) := by
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    tendsto_cutoff_product hF a (fun _ : Fin 2 => i) ![f,g]

theorem IsSpinSymmetric.coordinate_pair (hs : IsSpinSymmetric ν)
    (ht : IsTranslationInvariant ν) (i : Fin N) (x y : Site) :
    (∫ σ, (σ x).val i * (σ y).val i ∂ν.toMeasure) = spinTwoPoint ν (y-x) / (N : ℝ) := by
  have hc (z : Site) (j : Fin N) : Continuous fun σ : SpinConfiguration N => (σ z).val j :=
    (EuclideanSpace.proj j).continuous.comp (continuous_spin N z)
  have hp (j : Fin N) : Continuous fun σ : SpinConfiguration N =>
      (σ x).val j * (σ y).val j := (hc x j).mul (hc y j)
  have he (j : Fin N) : (∫ σ, (σ x).val j * (σ y).val j ∂ν.toMeasure) =
      ∫ σ, (σ x).val i * (σ y).val i ∂ν.toMeasure := by
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j i)
    have hu (σ : SpinConfiguration N) (z : Site) : (rotate U σ z).val i = (σ z).val j := by
      change (σ z).val (Equiv.swap j i i) = _
      rw [Equiv.swap_apply_right]
    simpa only [hu] using hs.integral_rotate U (hp i)
  have hv (σ : SpinConfiguration N) : inner ℝ (σ x).val (σ y).val =
      ∑ j, (σ x).val j * (σ y).val j := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp
  have h := integral_spin_inner_eq ht x y
  simp only [hv] at h
  rw [integral_finsetSum _ (fun j _ =>
    (hp j).integrable_of_hasCompactSupport (.of_compactSpace _))] at h
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [eq_div_iff (by positivity : (N : ℝ) ≠ 0), mul_comm]
  exact h

theorem IsSpinSymmetric.integral_cutoff_pair (hs : IsSpinSymmetric ν)
    (ht : IsTranslationInvariant ν) (a : Spacing) (i : Fin N) (f g : RealTest) (S : Finset Site) :
    (∫ σ, cutoff ν a i f S σ * cutoff ν a i g S σ ∂ν.toMeasure) =
      (∑ x ∈ S, ∑ y ∈ S, sampleCoeff ν a f x * sampleCoeff ν a g y *
        spinTwoPoint ν (y-x)) / (N : ℝ) := by
  let H (x y : Site) (σ : SpinConfiguration N) :=
    sampleCoeff ν a f x * sampleCoeff ν a g y * ((σ x).val i * (σ y).val i)
  have hc (x : Site) : Continuous fun σ : SpinConfiguration N => (σ x).val i :=
    (EuclideanSpace.proj i).continuous.comp (continuous_spin N x)
  have hi (x y : Site) : Integrable (H x y) ν.toMeasure :=
    ((hc x).mul (hc y)).integrable_of_hasCompactSupport (.of_compactSpace _) |>.const_mul _
  have he (σ : SpinConfiguration N) :
      cutoff ν a i f S σ * cutoff ν a i g S σ = ∑ x ∈ S, ∑ y ∈ S, H x y σ := by
    rw [cutoff_eq_sum, cutoff_eq_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y)),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun y _ => hi x y), Finset.sum_div]
  simp only [H, integral_const_mul, hs.coordinate_pair ht, mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
