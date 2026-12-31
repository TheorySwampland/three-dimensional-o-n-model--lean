module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Wall
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Support

/-! Translated dipoles and their finite differences are continuous
observations on the original lattice. A displacement of length at most
the order is the only enlargement of the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window

open QuantumFieldTheory.SpinField Critical Planar.Scaling Thermal Synchronous
open Planar.Stress.Fixed.Construction.Displacement (differences add_mem step_mem)
open Planar.Stress.Fixed.Construction.Displacement renaming step → axisStep
open QFTInfra.LatticeMaximalCorrelation (incr)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def diff (I : List (Fin 3)) (X : Reading) : Reading :=
  ⟨differences I X, Transfer.continuous_differences X.continuous I⟩

theorem diff_nil (X : Reading) : diff [] X = X := rfl

theorem diff_cons (i : Fin 3) (I : List (Fin 3)) (X : Reading)
    (σ : SpinConfiguration 2) :
    diff (i :: I) X σ = diff I X (shift (axisStep i) σ) - diff I X σ := rfl

def operation (I : List (Fin 3)) : Reading →ₗ[ℝ] Reading where
  toFun := diff I
  map_add' X Y := by
    induction I with
    | nil => rfl
    | cons i I ih =>
      ext σ
      change diff (i::I) (X+Y) σ = (diff (i::I) X + diff (i::I) Y) σ
      simp only [diff_cons, ih, ContinuousMap.add_apply]
      ring
  map_smul' c X := by
    induction I with
    | nil => rfl
    | cons i I ih =>
      ext σ
      change diff (i::I) (c • X) σ = (c • diff (i::I) X) σ
      simp only [diff_cons, ih, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
      ring

theorem operation_eq (I : List (Fin 3)) (X : Reading) : operation I X = diff I X := rfl

theorem diff_local {r : ℕ} {X : Reading} (h : DependsOn X (box r : Set Site))
    (I : List (Fin 3)) :
    DependsOn (diff I X) (box (r + I.length) : Set Site) := by
  induction I with
  | nil => exact h
  | cons i I ih =>
    rw [List.length_cons, ← add_assoc]
    intro σ τ he
    rw [diff_cons, diff_cons]
    refine congrArg₂ (· - ·) (ih ?_) (ih ?_)
    · intro x hx
      exact he _ (Cut.box_subset (Nat.add_comm ..).le (add_mem (step_mem i) hx))
    · intro x hx
      exact he _ (Cut.box_subset (Nat.le_succ _) hx)

variable {S : LatticeFamily} {H : Infrared.Dipole} {s : ℕ}

theorem sample_far (hS : IsRawField S) (z : Spacing → Spacing) (hs : 0 < s)
    (hH : H.Outside) :
    DependsOn (Infrared.sample hS z (reciprocal s hs) H) (box s : Set Site)ᶜ := by
  intro σ τ he
  refine Infrared.sample_congr hS z _ H fun x hx => hH _ ?_
  have hm : x ∈ box s := by
    by_contra hn
    exact hx (he x hn)
  rw [norm_sample_site, reciprocal, inv_mul_le_iff₀ (Nat.cast_pos.mpr hs), mul_one]
  exact mem_box_norm.mp hm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window
end
