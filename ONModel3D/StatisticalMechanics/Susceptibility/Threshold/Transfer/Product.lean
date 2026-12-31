module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Pairing
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Wall
import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Cancel
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Separate two insertions before estimating the norm of their joint
exterior prediction. The smaller predictions are pointwise Gibbs updates,
so the tower identity is usable for any enclosing finite region. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open MeasureTheory Projection Synchronous Direction
open Determinant (predict predict_depends)
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
open scoped ENNReal

variable {A B U : Finset Site} {X Y : Reading} {β : ℝ} {ν : State}

theorem predict_pull (β : ℝ) (X : Reading) (hy : DependsOn Y (A : Set Site)ᶜ) :
    predict β A (X*Y) = predict β A X * Y := by
  ext σ
  rw [ContinuousMap.mul_apply,predict_apply,predict_apply]
  exact ExternalField.resample_mul_exterior β A X Y
    (fun _ _ => hy fun _ hx => dite_eq_right hx) _

theorem predict_product (β : ℝ) (ha : A ⊆ U) (hb : B ⊆ U)
    (hd : Disjoint (neighborhood A) B) (hx : DependsOn X (A : Set Site))
    (hy : DependsOn Y (B : Set Site)) :
    predict β U (X * Y) = predict β U (predict β A X * predict β B Y) := by
  have hY : DependsOn Y (A : Set Site)ᶜ :=
    hy.mono fun _ hB hA => Finset.disjoint_left.mp hd (subset_neighborhood A hA) hB
  have hX : DependsOn (predict β A X) (B : Set Site)ᶜ :=
    (predict_depends (hx.mono (Finset.coe_subset.mpr (subset_neighborhood A)))
      (Finset.Subset.refl _)).mono fun _ h => Finset.disjoint_left.mp hd h
  rw [← predict_tower β ha,predict_pull β _ hY,← predict_tower β hb,
    mul_comm (predict β A X) Y,predict_pull β _ hX,mul_comm]

theorem moment_predict (hg : IsGibbsState β ν) (A : Finset Site) (X : Reading)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : moment ν p (predict β A X) ≤ moment ν p X := by
  unfold moment
  rw [eLpNorm_congr_ae (predict_condExp hg A X)]
  have hi : MemLp X p ν.toMeasure :=
    X.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  exact ENNReal.toReal_mono hi.eLpNorm_ne_top (eLpNorm_condExp_le_eLpNorm X hp)

theorem product_moment (hg : IsGibbsState β ν) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (ha : A ⊆ U) (hb : B ⊆ U) (hd : Disjoint (neighborhood A) B)
    (hx : DependsOn X (A : Set Site)) (hy : DependsOn Y (B : Set Site)) :
    moment ν p (predict β U (X*Y)) ≤
      moment ν (2*p) (predict β A X) * moment ν (2*p) (predict β B Y) := by
  rw [predict_product β ha hb hd hx hy]
  exact (moment_predict hg _ _ hp).trans (moment_mul ..)

theorem product_norm (hg : IsGibbsState β ν) {R : ℝ}
    (ha : A ⊆ Bond.ball R) (hb : B ⊆ Bond.ball R) (hd : Disjoint (neighborhood A) B)
    (hx : DependsOn X (A : Set Site)) (hy : DependsOn Y (B : Set Site)) :
    D ν (X*Y) R ≤ moment ν 4 (predict β A X) * moment ν 4 (predict β B Y) := by
  rw [D_eq hg]
  have h := product_moment hg (p := 2) (by norm_num) ha hb hd hx hy
  norm_num only [show (2:ℝ≥0∞)*2 = 4 by norm_num] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
