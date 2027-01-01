module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Normalize
import Mathlib.Tactic.Linarith

/-! Bound the change of partition by the mean excess field at the upper endpoint. -/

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


theorem field_mean (ν : ProbabilityMeasure (SpinConfiguration 2)) (ha : Local a)
    (hb : ∀ i ∉ Λ, b i = 0) :
    pairing ν (field b) (tilt a) = (∑ i ∈ Λ, b i * reading ν a i) * Z ν a := by
  have hc (i : Site) : Integrable (fun σ => b i * (spin i σ * tilt a σ)) ν.toMeasure :=
    (IsBoundedObservable.of_continuous (continuous_const.mul
      ((continuous_spin_at i).mul ha.continuous.rexp))).integrable ν
  have he (σ : SpinConfiguration 2) :
      field b σ * tilt a σ = ∑ i ∈ Λ, b i * (spin i σ * tilt a σ) := by
    rw [field_eq hb,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc ..
  simp only [pairing,he,integral_finsetSum _ (fun i _ => hc i),integral_const_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reading,Pressure.tilted,Z,mul_assoc,div_mul_cancel₀ _ (ha.pos ν).ne']

theorem Z_tangent (ν : ProbabilityMeasure (SpinConfiguration 2)) (ha : Local a)
    (hb : Local b) : Z ν (a+b) - Z ν a ≤ pairing ν (field b) (tilt (a+b)) := by
  have hi : Integrable (tilt (a+b)) ν.toMeasure := (IsBoundedObservable.of_continuous (ha.add hb).continuous.rexp).integrable ν
  have hj : Integrable (tilt a) ν.toMeasure := (IsBoundedObservable.of_continuous ha.continuous.rexp).integrable ν
  unfold Z
  rw [← integral_sub hi hj]
  refine integral_mono (hi.sub hj) ((IsBoundedObservable.of_continuous
    (hb.continuous.mul (ha.add hb).continuous.rexp)).integrable ν) fun σ => ?_
  change tilt (a+b) σ - tilt a σ ≤ field b σ * tilt (a+b) σ
  have hp : 0 < tilt (a+b) σ := exp_pos _
  have he : exp (-(field b σ)) * tilt (a+b) σ = tilt a σ := by
    rw [tilt_add ha hb, mul_left_comm,show tilt b σ = exp (field b σ) from rfl,← exp_add,neg_add_cancel,exp_zero,mul_one]
  have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (-(field b σ))) hp.le
  rw [he] at ht
  linarith only [ht]

theorem Z_double (ν : ProbabilityMeasure (SpinConfiguration 2)) (ha : Local a)
    (hb : ∀ i ∉ Λ, b i = 0)
    (he : ∑ i ∈ Λ, b i * reading ν (a+b) i ≤ 1/2) :
    Z ν (a+b) ≤ 2*Z ν a := by
  have hl : Local b := ⟨Λ,hb⟩
  have hp : 0 < Z ν (a+b) := (ha.add hl).pos ν
  have ht := Z_tangent ν ha hl
  rw [field_mean ν (ha.add hl) hb] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right he hp.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
