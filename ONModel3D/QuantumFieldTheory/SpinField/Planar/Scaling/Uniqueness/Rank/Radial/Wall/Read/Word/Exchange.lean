module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
import Mathlib.Tactic.Ring

/-! Read a dipole charge in a quarter-turn invariant observable by
doubling its first-coordinate reading. With one preceding cosine the
same identity tests the two signs of the replica pair together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Thermal Thermal.Infrared

variable {ν : Bond.State} {X : Bond.Observable}

private theorem active_of_free (hν : IsFreeBoundaryState betaChi ν) : Length.Return.Active ν :=
  ⟨betaChi,⟨betaChi_pos,le_rfl⟩,free_unique hν (XY.freeState_free betaChi_pos.le)⟩

private theorem cosine_sum (σ : SpinConfiguration 2) (x y : Site) :
    Replica.cosine (XY.evaluation x / XY.evaluation y) σ =
      (σ x).val 0 * (σ y).val 0 + (σ x).val 1 * (σ y).val 1 := by
  change XY.re (XY.point (σ x) / XY.point (σ y)) = _
  rw [← XY.inner_eq,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  have he (u v : Fin 2 → ℝ) :
      ∑ i, u i * star (v i) = u 0 * v 0 + u 1 * v 1 := by
    simp only [Fin.sum_univ_two,star_trivial]
  exact he _ _

theorem exchange_active (hν : Length.Return.Active ν) (hX : Stable X) (x y : Site) :
    Replica.reads ν X (XY.evaluation x / XY.evaluation y) =
      ∫ σ, X σ * (2 * (σ x).val 0 * (σ y).val 0) ∂ν.toMeasure := by
  have hc (x : Site) (i : Fin 2) : Continuous (fun σ : SpinConfiguration 2 => (σ x).val i) :=
    (EuclideanSpace.proj i).continuous.comp (continuous_spin 2 x)
  let g := fun i : Fin 2 => fun σ : SpinConfiguration 2 => X σ * ((σ x).val i * (σ y).val i)
  have hn (i) : Continuous (g i) := X.continuous.mul ((hc x i).mul (hc y i))
  have hi (i) := (hn i).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have he : (∫ σ, g 1 σ ∂ν.toMeasure) = ∫ σ, g 0 σ ∂ν.toMeasure := by
    refine Eq.trans ?_ (Critical.IsSpinSymmetric.integral_rotate hν.regular.symmetric turn (hn 0))
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change _ = X (rotateConfig turn σ) * (turn (σ x).val 0 * turn (σ y).val 0)
    rw [hX σ,turn_coord,turn_coord,neg_mul_neg]
    rfl
  have hw (σ : SpinConfiguration 2) :
      X σ * Replica.cosine (XY.evaluation x / XY.evaluation y) σ = g 0 σ + g 1 σ := by
    rw [cosine_sum,mul_add]
    rfl
  simp only [Replica.reads,hw]
  rw [integral_add (hi 0) (hi 1),he,← integral_add (hi 0) (hi 0)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change g 0 σ + g 0 σ = X σ * (2 * (σ x).val 0 * (σ y).val 0)
  rw [← two_mul,mul_assoc 2 ((σ x).val 0),mul_left_comm (X σ) 2]
  rfl

theorem exchange (hν : IsFreeBoundaryState betaChi ν) (hX : Stable X) (x y : Site) :
    Replica.reads ν X (XY.evaluation x / XY.evaluation y) =
      ∫ σ, X σ * (2 * (σ x).val 0 * (σ y).val 0) ∂ν.toMeasure :=
  exchange_active (active_of_free hν) hX x y

theorem pair_reads (ν : Bond.State) (X : Bond.Observable) (p q : Replica.Word) :
    Replica.Compute.pair (Replica.reads ν X) p q = Replica.reads ν (X * Replica.cosine p) q := by
  have hi (r : Replica.Word) :
      Integrable (fun σ => X σ * Replica.cosine r σ) ν.toMeasure :=
    (X.continuous.mul (Replica.cosine r).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hm (σ : SpinConfiguration 2) :
      (X * Replica.cosine p) σ * Replica.cosine q σ =
        (1/2:ℝ) * (X σ * Replica.cosine (p*q) σ + X σ * Replica.cosine (p/q) σ) := by
    rw [ContinuousMap.mul_apply,mul_assoc,← ContinuousMap.mul_apply,Replica.cosine_mul,
      ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
    ring
  unfold Replica.Compute.pair Replica.reads
  simp_rw [hm]
  rw [integral_const_mul,integral_add (hi _) (hi _)]
  ring

theorem exchange_pair_active (hν : Length.Return.Active ν) (hX : Stable X)
    {p : Replica.Word} (hp : Stable (Replica.cosine p)) (x y : Site) :
    Replica.Compute.pair (Replica.reads ν X) p (XY.evaluation x / XY.evaluation y) =
      ∫ σ, X σ * Replica.cosine p σ * (2 * (σ x).val 0 * (σ y).val 0) ∂ν.toMeasure := by
  rw [pair_reads]
  exact exchange_active hν (fun σ => by simp only [ContinuousMap.mul_apply,hX σ,hp σ]) x y

theorem exchange_pair (hν : IsFreeBoundaryState betaChi ν) (hX : Stable X)
    {p : Replica.Word} (hp : Stable (Replica.cosine p)) (x y : Site) :
    Replica.Compute.pair (Replica.reads ν X) p (XY.evaluation x / XY.evaluation y) =
      ∫ σ, X σ * Replica.cosine p σ * (2 * (σ x).val 0 * (σ y).val 0) ∂ν.toMeasure :=
  exchange_pair_active (active_of_free hν) hX hp x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
