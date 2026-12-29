module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Origin
import Mathlib.Tactic.Positivity

/-! A scalar change of units tending to one causes a vanishing
second-moment error in a fixed Lipschitz magnetic row. No bound
uniform in the depth or the dimension of the row is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart

open MeasureTheory Filter Critical NonGaussian Scaling Layer.Match
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2}
    {l : Filter ℕ} {L : ℕ → ℕ} {C : ℝ}

def total (X : Sphere.Row) (ω : Field 2) :=
  ∑ j, ω (componentTest (N := 2) (X.color j) (X.test j)) ^ 2

theorem sample_integral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (L : ℕ) {g : Field 2 → ℝ} (hg : Measurable g) :
    (∫ σ, g (Sphere.sample ν S L σ) ∂ν.toMeasure) =
      ∫ ω, g ω ∂(law ν S (Pack.boxUnit hν) (Bump.mesh L)).toMeasure := by
  rw [law,ProbabilityMeasure.toMeasure_map,
    integral_map ((lattice_scaled hS (Pack.boxUnit hν) _).1).aemeasurable hg.aestronglyMeasurable]
  simp only [Pack.box_scale,Sphere.sample]

theorem perturb (X : Sphere.Row)
    (hx : ∀ x y, |X.rule x - X.rule y| ≤ C * ‖y-x‖) (a : ℝ) (ω : Field 2) :
    (X.apply (a • ω) - X.apply ω)^2 ≤ (C*|a-1|)^2 * total X ω := by
  let y (j : X.index) := ω (componentTest (N := 2) (X.color j) (X.test j))
  have h : ‖y‖^2 ≤ total X ω := by
    have hp : 0 ≤ total X ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply (Real.le_sqrt (norm_nonneg _) hp).mp
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    apply (Real.le_sqrt (norm_nonneg _) hp).mpr
    rw [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (f := fun j => (y j)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have he := hx (a • y) y
  rw [norm_sub_rev,show a • y - y = (a-1) • y by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,← mul_assoc] at he
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

theorem total_limit {U : ℕ → FieldLaw 2} (h : HasFieldLimit l U μ) (X : Sphere.Row) :
    (∀ k, Integrable (total X) (U k).toMeasure) ∧
      Tendsto (fun k => ∫ ω, total X ω ∂(U k).toMeasure) l (𝓝 (∫ ω, total X ω ∂μ.toMeasure)) := by
  let f (j : X.index) := componentTest (N := 2) (X.color j) (X.test j)
  have he (j : X.index) :
      Integrable (fun ω => (ω (f j))^2) μ.toMeasure ∧
      (∀ k, Integrable (fun ω => (ω (f j))^2) (U k).toMeasure) ∧
      Tendsto (fun k => ∫ ω, (ω (f j))^2 ∂(U k).toMeasure) l
        (𝓝 (∫ ω, (ω (f j))^2 ∂μ.toMeasure)) := by
    simpa only [mixedMoment,Fin.prod_const] using h.2 2 (fun _ => f j)
  refine ⟨fun k => integrable_finsetSum _ fun j _ => (he j).2.1 k,?_⟩
  have hm := tendsto_finsetSum Finset.univ (fun j _ => (he j).2.2)
  rw [show (∫ ω, total X ω ∂μ.toMeasure) = ∑ j, ∫ ω, (ω (f j))^2 ∂μ.toMeasure from
    integral_finsetSum _ (fun j _ => (he j).1)]
  exact hm.congr fun k => (integral_finsetSum _ (fun j _ => (he j).2.1 k)).symm

theorem perturb_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : HasFieldLimit l (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (L k))) μ)
    (X : Sphere.Row) (hx : ∀ x y, |X.rule x - X.rule y| ≤ C * ‖y-x‖)
    {a : ℕ → ℝ} (ha : Tendsto a l (𝓝 1)) :
    Tendsto (fun k => ∫ σ, (X.apply (a k • Sphere.sample ν S (L k) σ) -
      X.apply (Sphere.sample ν S (L k) σ))^2 ∂ν.toMeasure) l (𝓝 0) := by
  obtain ⟨hi,ht⟩ := total_limit h X
  have hu := (((ha.sub_const 1).abs.const_mul C).pow 2).mul ht
  rw [sub_self,abs_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at hu
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hu
  let g (ω : Field 2) := (X.apply (a k • ω) - X.apply ω)^2
  have hg : Measurable g :=
    ((X.continuous_apply.comp (continuous_const_smul _)).sub X.continuous_apply).measurable.pow_const _
  rw [sample_integral hν hS _ hg,← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hi k).const_mul _) (.of_forall (perturb X hx (a k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
end
