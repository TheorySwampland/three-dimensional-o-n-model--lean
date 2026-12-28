module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Uniform control of the two inner normalizations

Integrating the reciprocal of the projected weight recovers the reciprocal
normalization. The comparison is applied in the punctured volumes, where
the observation is separated from the outer cut.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Fourth

open Report WallGate WallGate.Angle
open NonGaussian.Threshold (betaChi_pos)

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {t s n L : ℕ} {A : ℝ}
    {φ : ℕ → ℕ} {X : Observable}

theorem punctured_pair (h : 4 * t + 1 < s) (hsL : s < L) (hn : 4 * L ≤ n)
    (hA : 0 < A) (ha : Cost betaChi (Arm.window t (4 * L)) (Arm.window t L) (cubeWall (4 * L)) A)
    (hx : Continuous X) (hp : ∀ σ, 0 ≤ X σ) (hs : DependsOn X (cubeWall s : Set Site)) :
    (∫ σ, X σ ∂(punctured t n).toMeasure) ≤
      A * ∫ σ, X σ ∂(punctured t (4 * L)).toMeasure := by
  have hu : cubeWall s ⊆ Arm.window t L :=
    (Arm.window_wall (by omega)).trans (Arm.window_mono t hsL.le)
  have hv := (wall_nonempty (by omega : 1 ≤ s)).mono (hu.trans (Arm.window_mono t (by omega : L ≤ n)))
  let o : ↥(Arm.window t n) := Classical.choice hv.to_subtype
  have he := (Arm.collar_family (by omega : 4 * t < L) hn).estimate betaChi_pos.le o
    (C := fun _ => A) (F := fun _ => X) (fun _ => hA) (fun _ => ha) (fun _ => hx)
    (fun _ => hp) (fun _ => hs.mono (Finset.coe_subset.mpr hu))
  simp only [Fintype.prod_unique] at he
  exact he

theorem punctured_limit (h : 4 * t + 1 < s) (hsL : s < L) (hφ : StrictMono φ)
    (hq : Tendsto (fun j => punctured t (φ j)) atTop (𝓝 q))
    (hA : 0 < A) (ha : Cost betaChi (Arm.window t (4 * L)) (Arm.window t L) (cubeWall (4 * L)) A)
    (hx : Continuous X) (hp : ∀ σ, 0 ≤ X σ) (hs : DependsOn X (cubeWall s : Set Site)) :
    (∫ σ, X σ ∂q.toMeasure) ≤ A * ∫ σ, X σ ∂(punctured t (4 * L)).toMeasure := by
  apply le_of_tendsto (tendsto_wall h hφ hq (.of_continuous hx) hs)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (4 * L))] with j hj
  exact punctured_pair h hsL hj hA ha hx hp hs

theorem mass_control (hν : IsFreeBoundaryState betaChi ν)
    (h : 4 * t + 1 < s) (hsL : s < L) (hφ : StrictMono φ)
    (hq : Tendsto (fun j => punctured t (φ j)) atTop (𝓝 q))
    (hA : 0 < A) (ha : Cost betaChi (Arm.window t (4 * L)) (Arm.window t L) (cubeWall (4 * L)) A) :
    mass t (freeCube L) ≤ A * mass t ν := by
  let G : Observable := fun σ => (middle t s σ)⁻¹
  have hg : Continuous G := (middle_continuous h).inv₀ fun σ => (middle_pos t s σ).ne'
  have hp (σ) : 0 < G σ := inv_pos.mpr (middle_pos t s σ)
  have hb := IsBoundedObservable.of_continuous hg
  have hl : DependsOn G (cubeWall s : Set Site) := fun _ _ he => congrArg Inv.inv (middle_support h he)
  have hu := punctured_limit h hsL hφ hq hA ha hg (fun _ => (hp _).le) hl
  have h₁ := middle_limit hν h hφ hq hb hl
  have h₂ := middle_finite h (by omega : s < 4 * L) hb hl
  have he (σ) : G σ * middle t s σ = 1 := inv_mul_cancel₀ (middle_pos _ _ σ).ne'
  simp only [he, integral_const, probReal_univ, one_smul] at h₁ h₂
  change 1 = mass t (freeCube L) * (∫ σ, G σ ∂(punctured t (4 * L)).toMeasure) at h₂
  calc
    _ = mass t (freeCube L) * (mass t ν * ∫ σ, G σ ∂q.toMeasure) := by rw [← h₁, mul_one]
    _ ≤ mass t (freeCube L) * (mass t ν * (A * ∫ σ, G σ ∂(punctured t (4 * L)).toMeasure)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (mass_pos _ _).le) (mass_pos _ _).le
    _ = A * mass t ν * (mass t (freeCube L) * ∫ σ, G σ ∂(punctured t (4 * L)).toMeasure) := by ring
    _ = _ := by rw [← h₂, mul_one]

end Fourth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
