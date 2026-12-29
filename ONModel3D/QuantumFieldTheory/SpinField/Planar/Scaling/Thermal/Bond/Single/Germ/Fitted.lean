module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Clamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Exterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! A polynomial approximation at each mesh. It reads only the inner ball,
and is invariant pointwise under the full spin isometry group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open Infrared (Dipole)


variable {n : ℕ} {H : Dipole}

def fitted (hS : IsRawField S) (z : Spacing → Spacing) (hn : 0 < n)
    (H : Dipole) (K i : ℕ) : Observable :=
  clamp (Infrared.sample hS z (reciprocal n hn) H) K i

theorem fitted_bound (hS : IsRawField S) (z : Spacing → Spacing) (hn : 0 < n) (H : Dipole)
    (K i : ℕ) (σ) : |fitted hS z hn H K i σ| ≤ (K:ℝ) + 1 := clamp_bound ..

theorem fitted_word (hS : IsRawField S) (z : Spacing → Spacing) (hn : 0 < n)
    (ha : H.Admissible) (K i : ℕ) : InteriorWord (fitted hS z hn H K i) :=
  clamp_word (sample_word hS z _ ha) K i

theorem fitted_local (hS : IsRawField S) (z : Spacing → Spacing) (hn : 0 < n)
    (hi : H.Inside) (K i : ℕ) :
    DependsOn (fitted hS z hn H K i) (Barrier.inner n : Set Site) := by
  intro σ τ he
  unfold fitted clamp applyPolynomial
  simp only [ContinuousMap.coe_mk]
  congr 1
  apply Infrared.sample_congr
  intro x hx
  refine hi _ ?_
  by_contra! hm
  apply hx
  apply he x
  apply mem_ball.mpr
  have h₁ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let p := fun i => (reciprocal n hn).val * (x i:ℝ)
  have hg : radius p < 1/8 := by
    rw [radius,Real.sqrt_lt' (by norm_num)]
    refine (Finset.sum_le_sum (g := fun _ : Fin 3 => ((1:ℝ)/16)^2) fun j _ => ?_).trans_lt ?_
    · exact sq_le_sq.mpr ((Real.norm_eq_abs _).symm.le.trans
        (((norm_le_pi_norm p j).trans hm).trans (le_abs_self _)))
    norm_num
  unfold p at hg
  rw [radius_sample hn, div_lt_iff₀ h₁] at hg
  linarith only [hg]

theorem fitted_orthogonal (hS : IsRawField S) (z : Spacing → Spacing) (hn : 0 < n)
    (ha : H.Admissible) (K i : ℕ) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ) :
    fitted hS z hn H K i (rotateConfig U σ) = fitted hS z hn H K i σ := by
  unfold fitted clamp applyPolynomial
  simp only [ContinuousMap.coe_mk]
  congr 1
  rw [sample_spread hS z _ ha]
  simp only [spread,ContinuousMap.sum_apply,ContinuousMap.smul_apply,link_read]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (_ • ·) (U.inner_map_map (σ j.1).val (σ j.2).val)

theorem InteriorWord.center {X : Observable} (hx : InteriorWord X) (ν : Bond.State) :
    InteriorWord (Infrared.center ν X) := by
  have hc (c : ℝ) : InteriorWord (ContinuousMap.const _ c) := by
    rw [show ContinuousMap.const (SpinConfiguration 2) c = c • (1 : Observable)
      from ContinuousMap.ext fun _ => (mul_one c).symm]
    exact words.smul_mem _ InteriorWord.one
  exact words.sub_mem hx (hc _)

theorem center_bound {K : ℝ} (ν : Bond.State) {X : Observable} (hx : ∀ σ, |X σ| ≤ K)
    (σ) : |Infrared.center ν X σ| ≤ 2*K := by
  have hv : |∫ σ, X σ ∂ν.toMeasure| ≤ K := by
    refine (abs_integral_le_integral_abs ..).trans ?_
    simpa only [integral_const,probReal_univ,one_smul] using integral_mono
      (X.continuous.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)).abs
      (integrable_const _) hx
  exact (abs_sub _ _).trans ((add_le_add (hx σ) hv).trans_eq (two_mul K).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
