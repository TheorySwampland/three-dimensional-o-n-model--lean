module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Tangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the number of lattice sites to choose the available positive perturbation. -/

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



def factor (B R : ℝ) := (1000 * B * R^3)⁻¹

variable {R : ℝ}

theorem factor_pos (hB : 1 ≤ B) (hR : 1 ≤ R) : 0 < factor B R :=
  inv_pos.mpr (by have := zero_lt_one.trans_le hB; have := zero_lt_one.trans_le hR; positivity)

theorem factor_le (hB : 1 ≤ B) (hR : 1 ≤ R) : factor B R ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hB) (one_le_pow₀ hR))

def area (R t : ℝ) := box ⌈2*R*Equator.Quiet.Profile.width t⌉₊

theorem area_bound (hR : 1 ≤ R) (t : ℝ) :
    ((area R t).card:ℝ) ≤ 343 * R^3 * (Equator.Quiet.Profile.width t:ℝ)^3 := by
  have hN : (1:ℝ) ≤ Equator.Quiet.Profile.width t := by exact_mod_cast width_pos t
  have hr := zero_lt_one.trans_le hR
  have he := Nat.ceil_lt_add_one (show 0 ≤ 2*R*Equator.Quiet.Profile.width t by positivity)
  rw [area,StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) (b := 7*R*Equator.Quiet.Profile.width t) ?_ 3).trans_eq (by ring)
  linarith only [he,one_le_mul_of_one_le_of_one_le hR hN]

def Capped (ν : ProbabilityMeasure (SpinConfiguration 2)) (t R : ℝ) (a : Site → ℝ) : Prop :=
  (∀ i ∉ area R t, a i = 0) ∧ 0 ≤ a ∧ ∀ i, a i ≤ scale ν t

theorem Capped.cost (h : Capped ν t R a) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hu : ∀ i, reading ν (a+factor B R • a) i / amp ν t ≤ B) :
    Z ν (a+factor B R • a) ≤ 2*Z ν a := by
  have hf := factor_pos hB hR
  have hp := amp_pos ν t
  have h₀ : Local a := ⟨area R t,h.1⟩
  apply Z_double ν h₀ (Λ := area R t) (fun i hi => by rw [Pi.smul_apply,h.1 i hi,smul_zero])
  have hb := zero_lt_one.trans_le hB
  have hr := zero_lt_one.trans_le hR
  refine (Finset.sum_le_sum (g := fun _ => (factor B R * scale ν t) * (B*amp ν t))
    (fun i _ => ?_)).trans ?_
  · refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp (hu i)) (mul_nonneg hf.le (h.2.1 i))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.2.2 i) hf.le) (by positivity)
  rw [Finset.sum_const,nsmul_eq_mul]
  have hs := scale_pos ν t
  refine (mul_le_mul_of_nonneg_right (area_bound hR t) (by positivity)).trans ?_
  have hn := width_pos t
  have hh : (0:ℝ) < Equator.Quiet.Profile.width t := Nat.cast_pos.mpr hn
  unfold factor scale
  apply le_trans _ (show (343:ℝ)/1000 ≤ 1/2 by norm_num)
  apply le_of_eq
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
