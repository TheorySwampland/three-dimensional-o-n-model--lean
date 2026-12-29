module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Exterior

/-! Neutral magnetic words on the actual lattice. The comparison
to the aligned boundary and the free box keeps the entire free word.
Both exterior arms can be estimated at criticality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open NonGaussian MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Dipole (corr)
open Dose (pair arm)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : ℕ → ℝ} {k M R : ℕ} {r A D β t : ℝ} {x y : Fin k → Site} {Λ : Finset Site}

theorem lower (hβ : 0 ≤ β) (hx : ∀ i, x i ∈ Λ) (hy : ∀ i, y i ∈ Λ) :
    corr (XY.freeLaw β Λ) (signal x y) ≤ corr (XY.freeState β) (signal x y) := by
  let a := fun i => (⟨x i,hx i⟩ : ↥Λ)
  let b := fun i => (⟨y i,hy i⟩ : ↥Λ)
  exact (reading a b _).le.trans ((XY.readings_le_free_cluster hβ le_rfl (Finset.Subset.refl Λ)
    eventually_subset_box (XY.freeState_cluster β) _ 1).trans_eq (reading a b _).symm)

theorem upper (hβ : 0 ≤ β) (hx : ∀ i, x i ∈ Λ) (hy : ∀ i, y i ∈ Λ) :
    corr (XY.freeState β) (signal x y) ≤ corr (XY.plusLaw β Λ) (signal x y) := by
  let a := fun i => (⟨x i,hx i⟩ : ↥Λ)
  let b := fun i => (⟨y i,hy i⟩ : ↥Λ)
  exact (reading a b _).le.trans ((XY.charge_le_plus hβ le_rfl (XY.freeState_gibbs β)
    (Finset.Subset.refl Λ) _ 1).trans_eq (reading a b _).symm)

theorem table_upper (hν : IsFreeBoundaryState betaChi ν)
    (hβ : 0 ≤ temperature betaChi T R t)
    (hx : ∀ i, x i ∈ box (M*R)) (hy : ∀ i, y i ∈ box (M*R)) :
    corr (Dose.table ν T M R t) (signal x y) ≤
      corr (XY.plusLaw (temperature betaChi T R t) (box (M*R))) (signal x y) := by
  let Λ := box (M*R)
  let a := fun i => (⟨x i,hx i⟩ : ↥Λ)
  let b := fun i => (⟨y i,hy i⟩ : ↥Λ)
  let β := temperature betaChi T R t
  let F := observe (XY.chargeTest (signal a b) 1)
  refine (reading a b _).le.trans (le_trans ?_ (reading a b _).symm.le)
  rw [readings,readings,XY.plusLaw,integral_updateLaw,Dose.resample_table hν]
  have h := integral_mono (μ := (Dose.table ν T M R t).toMeasure)
    ((continuous_resample β Λ F).integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const (resample β Λ F XY.aligned))
    (XY.resample_charge_le hβ le_rfl (Finset.Subset.refl Λ) (signal a b) 1)
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem inside (M : ℕ) {i : Site} (hi : i ∈ box R) : i ∈ box ((M+1)*R) :=
  Critical.Cut.box_subset (Nat.le_mul_of_pos_left _ (Nat.succ_pos M)) hi

theorem box_bound (hβ : β ∈ Set.Icc 0 betaChi) (hr : 0 < r) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hx : ∀ i, x i ∈ box R) (hy : ∀ i, y i ∈ box R)
    (h : ∀ i j, r * spinTwoPoint (XY.freeState β) (y j - x i) ≤ D)
    (ha : r * arm betaChi (box (M*R)) 0 ^ 2 ≤ A) :
    r^k * corr (XY.plusLaw β (box ((M+1)*R))) (signal x y) ≤
      r^k * corr (XY.freeLaw β (box ((M+1)*R))) (signal x y) + A * loss (D+A) k := by
  let Λ := box ((M+1)*R)
  let a := fun i => (⟨x i,inside M (hx i)⟩ : ↥Λ)
  let b := fun i => (⟨y i,inside M (hy i)⟩ : ↥Λ)
  have hu (i j) : r * (arm β Λ (x i) * arm β Λ (y j)) ≤ A := by
    rw [sq] at ha
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (Dose.arm_center M hβ (hx i)) (Dose.arm_center M hβ (hy j))
        (Dose.arm_nonneg hβ.1 (inside M (hy j))) ((Dose.arm_nonneg hβ.1
          (inside M (hx i))).trans (Dose.arm_center M hβ (hx i)))) hr.le).trans ha
  refine plus_le a b hβ.1 hr (add_nonneg hD hA) hA ?_ hu
  intro i j
  have hp := Dose.pair_plus_le hβ.1 (inside M (hx i)) (inside M (hy j))
  have hf := Dose.pair_free_le hβ.1 (inside M (hx i)) (inside M (hy j))
  refine (mul_le_mul_of_nonneg_left hp hr.le).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left hf hr.le).trans (h i j)) (hu i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
