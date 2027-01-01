module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Series
import Mathlib.Tactic.Ring

/-! Positivity of all longitudinal moments is preserved under a positive external field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

variable {X : Observable}


def Positive (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) : Prop :=
  Continuous X ∧ ∀ (n : ℕ) (p : Fin n → Site),
    0 ≤ ∫ σ, X σ * ∏ j, spin (p j) σ ∂ν.toMeasure

theorem positive_one (hν : IsFreeBoundaryState betaChi ν) : Positive ν (fun _ => 1) := by
  refine ⟨continuous_const,fun n p => ?_⟩
  simp only [one_mul]
  exact (NonGaussian.Mesh.input_of_free hν).positive n (fun _ => 0) p

theorem Positive.spin_mul (h : Positive ν X) (i : Site) :
    Positive ν (fun σ => X σ * spin i σ) := by
  refine ⟨h.1.mul (continuous_spin_at i),fun n p => ?_⟩
  have he := h.2 (n+1) (Fin.cons i p)
  simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc] using he

theorem positive_spin (hν : IsFreeBoundaryState betaChi ν) (i : Site) :
    Positive ν (spin i) := by simpa only [one_mul] using (positive_one hν).spin_mul i

theorem Positive.total (h : Positive ν X) : 0 ≤ ∫ σ, X σ ∂ν.toMeasure := by
  simpa only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] using h.2 0 Fin.elim0

theorem Positive.field_mul (h : Positive ν X) (ha : Local a) (he : 0 ≤ a) :
    Positive ν (fun σ => X σ * field a σ) := by
  refine ⟨h.1.mul ha.continuous,fun n p => ?_⟩
  obtain ⟨Λ,hΛ⟩ := ha
  have hi (i : Site) : Integrable
      (fun σ => a i * (X σ * spin i σ * ∏ j, spin (p j) σ)) ν.toMeasure :=
    (IsBoundedObservable.of_continuous (continuous_const.mul
      ((h.1.mul (continuous_spin_at i)).mul
        (continuous_finsetProd _ fun j _ => continuous_spin_at (p j))))).integrable ν
  have hu (σ : SpinConfiguration 2) :
      X σ * field a σ * ∏ j, spin (p j) σ =
        ∑ i ∈ Λ, a i * (X σ * spin i σ * ∏ j, spin (p j) σ) := by
    rw [field_eq hΛ,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by unfold spin; ring
  simp_rw [hu]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_nonneg fun i _ => by
    rw [integral_const_mul]
    exact mul_nonneg (he i) ((h.spin_mul i).2 n p)

theorem Positive.power (h : Positive ν X) (ha : Local a) (he : 0 ≤ a) (n : ℕ) :
    Positive ν (fun σ => X σ * (field a σ)^n) := by
  induction n with
  | zero => simpa only [pow_zero,mul_one] using h
  | succ n ih => simpa only [pow_succ,mul_assoc] using ih.field_mul ha he

theorem Positive.coeff (h : Positive ν X) (ha : Local a) (he : 0 ≤ a) (n : ℕ) :
    0 ≤ Pressure.term ν X (field a) n :=
  div_nonneg (h.power ha he n).total (Nat.cast_nonneg _)

theorem Positive.tilt_mul (h : Positive ν X) (ha : Local a) (he : 0 ≤ a) :
    Positive ν (fun σ => X σ * tilt a σ) := by
  refine ⟨h.1.mul ha.continuous.rexp,fun n p => ?_⟩
  let Y : Observable := fun σ => X σ * ∏ j, spin (p j) σ
  have hc : Continuous Y := h.1.mul (continuous_finsetProd _ fun j _ => continuous_spin_at (p j))
  have hs := Pressure.real_expansion ν (IsBoundedObservable.of_continuous hc) ha.continuous
  have hu (σ : SpinConfiguration 2) :
      X σ * tilt a σ * ∏ j, spin (p j) σ = Y σ * exp (field a σ) := mul_right_comm ..
  simp_rw [hu]
  change 0 ≤ pairing ν Y (fun σ => exp (field a σ))
  rw [← hs.tsum_eq]
  refine tsum_nonneg fun m => div_nonneg ?_ (Nat.cast_nonneg _)
  unfold pairing Y
  simp_rw [mul_right_comm (X _) (∏ j, spin (p j) _) ((field a _) ^ m)]
  exact (h.power ha he m).2 n p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
