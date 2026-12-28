module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Association

/-!
# Signs at fixed amplitudes

A signed horizontal field is compared to its aligned envelope. In the
vertical sector adding nonnegative interactions with the recorded
clusters increases the response to a nonnegative field.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Critical Critical.AxialComparison MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E D : Type}

/-- Amplitude-dependent interaction strengths, including monomials of degree one. -/
abbrev Coupling (V E : Type) := (V → I) → E → ℝ

structure Increasing (B : Coupling V E) : Prop where
  continuous : Continuous B
  nonneg : 0 ≤ B
  mono : Monotone B

structure Ferromagnetic (B : Coupling V E) : Prop extends Increasing B where
  lattice : ∀ u v, B u - B (u ⊓ v) ≤ B (u ⊔ v) - B v

structure Dominated (A X : Coupling V E) : Prop where
  continuous : Continuous X
  absv : ∀ u e, |X u e| ≤ A u e
  diff : ∀ u v, u ≤ v → ∀ e, |X v e - X u e| ≤ A v e - A u e

structure Increased (B Y : Coupling V E) : Prop where
  continuous : Continuous Y
  le : B ≤ Y
  diff : ∀ u v, u ≤ v → B v - B u ≤ Y v - Y u

theorem Increasing.increased {B H : Coupling V E} (hB : Continuous B)
    (hH : Increasing H) : Increased B (B + H) := by
  refine ⟨hB.add hH.continuous, le_add_of_nonneg_right hH.nonneg, ?_⟩
  intro u v e
  simp only [Pi.add_apply]
  rw [add_sub_add_comm]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (hH.mono e))

variable [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]

/-- Finite sign partition. Signs at unused sites are summed as well. -/
def partition (p : E → V → ℕ) (A : Coupling V E) (u : V → I) : ℝ :=
  numerator Finset.univ p (A u) 0

theorem partition_positive (p : E → V → ℕ) (A : Coupling V E) (u : V → I) :
    0 < partition p A u := partition_pos _ _ _

theorem continuous_partition (p : E → V → ℕ) {A : Coupling V E} (hA : Continuous A) :
    Continuous (partition p A) := by
  unfold partition numerator boltzmann
  refine continuous_finsetSum _ fun b _ => Continuous.mul_const ?_ _
  exact (continuous_finsetSum _ fun e _ =>
    ((continuous_apply e).comp hA).mul_const _).rexp

theorem Ferromagnetic.block {B : Coupling V E} (hB : Ferromagnetic B) (p : E → V → ℕ) :
    BlockPartition (partition p B) :=
  ⟨continuous_partition p hB.continuous, partition_positive p B,
    fun u v => sign_partition_lattice p (hB.nonneg _)
      (hB.mono inf_le_left) (hB.mono inf_le_right) (hB.lattice u v)⟩

theorem Dominated.relative {A X : Coupling V E} (h : Dominated A X) (p : E → V → ℕ) :
    Relative (partition p X) (partition p A) :=
  fun u v e => Amplitude.signed_ratio p (h.absv u) (h.diff u v e)

theorem Increased.relative {B Y : Coupling V E} (h : Increased B Y)
    (hB : Increasing B) (p : E → V → ℕ) :
    Relative (fun u => partition p Y (otherBlock u)) (fun u => partition p B (otherBlock u)) := by
  intro u v e
  have hv := antitone_otherBlock e
  rw [mul_comm, mul_comm (partition p Y (otherBlock u))]
  exact sign_partition_lattice p (hB.nonneg _) (hB.mono hv) (h.le _) (h.diff _ _ hv)

theorem partition_product {B Y H : Coupling V E} (h : Increased B Y)
    (hB : Increasing B) (hH : Increasing H) (p : E → V → ℕ) (u : V → I) :
    partition p Y u * partition p (B + H) u ≤
      partition p B u * partition p (Y + H) u := by
  rw [mul_comm]
  refine sign_partition_lattice p (hB.nonneg u) (le_add_of_nonneg_right (hH.nonneg u))
    (h.le u) ?_
  simp only [Pi.add_apply, add_sub_cancel_left, le_refl]

/-- Product of the two sign sums at complementary squared amplitudes. -/
def jointWeight (p : E → V → ℕ) (q : D → V → ℕ) (A : Coupling V E) (B : Coupling V D)
    (u : V → I) : ℝ := partition p A u * partition q B (otherBlock u)

theorem continuous_jointWeight (p : E → V → ℕ) (q : D → V → ℕ)
    {A : Coupling V E} {B : Coupling V D} (hA : Continuous A) (hB : Continuous B) :
    Continuous (jointWeight p q A B) :=
  (continuous_partition p hA).mul ((continuous_partition q hB).comp continuous_otherBlock)

theorem relative_jointWeight (p : E → V → ℕ) (q : D → V → ℕ)
    {A X : Coupling V E} {B Y : Coupling V D} (hB : Increasing B)
    (hX : Dominated A X) (hY : Increased B Y) :
    Relative (jointWeight p q X Y) (jointWeight p q A B) := by
  intro u v e
  unfold jointWeight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (partition p X u)]
  exact mul_le_mul (hX.relative p u v e) (hY.relative hB q u v e)
    (mul_nonneg (partition_positive _ _ _).le (partition_positive _ _ _).le)
    (mul_nonneg (partition_positive _ _ _).le (partition_positive _ _ _).le)

theorem compare_partitions (μ : Measure I) [IsProbabilityMeasure μ]
    (p : E → V → ℕ) (q : D → V → ℕ)
    {A X : Coupling V E} {B Y H : Coupling V D}
    (hA : Ferromagnetic A) (hB : Ferromagnetic B)
    (hX : Dominated A X) (hY : Increased B Y) (hH : Increasing H) :
    (∫ u, jointWeight p q X Y u ∂Measure.pi fun _ => μ) *
      (∫ u, jointWeight p q A (B + H) u ∂Measure.pi fun _ => μ) ≤
    (∫ u, jointWeight p q A B u ∂Measure.pi fun _ => μ) *
      (∫ u, jointWeight p q X (Y + H) u ∂Measure.pi fun _ => μ) := by
  have hAA : Dominated A A := ⟨hA.continuous, fun u e => (abs_of_nonneg (hA.nonneg u e)).le,
    fun _ _ h e => (abs_of_nonneg (sub_nonneg.mpr (hA.mono h e))).le⟩
  refine compare_integrals μ ((hA.block p).combine (hB.block q))
    (continuous_jointWeight p q hX.continuous hY.continuous)
    (continuous_jointWeight p q hA.continuous (hB.continuous.add hH.continuous))
    (continuous_jointWeight p q hX.continuous (hY.continuous.add hH.continuous))
    (relative_jointWeight p q hB.toIncreasing hX hY)
    (relative_jointWeight p q hB.toIncreasing hAA (hH.increased hB.continuous)) ?_
  intro u
  unfold jointWeight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (partition p A u), mul_comm (partition p X u)]
  exact mul_le_mul_of_nonneg_left (partition_product hY hB.toIncreasing hH _ _)
    (mul_nonneg (partition_positive _ _ _).le (partition_positive _ _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
