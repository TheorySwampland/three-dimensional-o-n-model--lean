module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Front

/-! Bound both perturbed positive quantities uniformly for truncated flat sources. -/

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


variable {R : ℝ}

theorem Capped.uniform (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B ≥ (1:ℝ), ∃ N : ℕ, ∀ {t R : ℝ}, N ≤ Equator.Quiet.Profile.width t → 1 ≤ R →
      ∀ {a : Site → ℝ}, Capped ν t R a →
        center ν t (a+factor B R • a) ≤ B ∧ Z ν (a+factor B R • a) ≤ 2*Z ν a := by
  obtain ⟨U,_,N,hu⟩ := upper hν (B := 2) two_pos.le
  let D := max 1 U
  have hD : 1 ≤ D := le_max_left ..
  refine ⟨D,hD,N,?_⟩
  intro t R ht hR a ha
  have h₀ : Local a := ⟨area R t,ha.1⟩
  have hf := factor_pos hD hR
  have hh : ∀ i, reading ν (a+factor D R • a) i / amp ν t ≤ D := by
    intro i
    refine (hu t ht _ (h₀.add (h₀.smul _))
      (add_nonneg ha.2.1 (smul_nonneg hf.le ha.2.1)) ?_ i).trans (le_max_right ..)
    intro j
    change a j + factor D R * a j ≤ _
    rw [mul_two]
    exact add_le_add (ha.2.2 j)
      ((mul_le_of_le_one_left (ha.2.1 j) (factor_le hD hR)).trans (ha.2.2 j))
  exact ⟨hh 0,ha.cost hD hR hh⟩

theorem flat_capped (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hR : 0 < R) :
    Capped ν t R (coeff ν t (front hν t le_rfl hR)) := by
  refine ⟨fun i hi => ?_,coeff_nonneg (front_window hν le_rfl hR t) _ _,fun i => ?_⟩
  · have hu : 2*R ≤ ‖loc t i‖ := by
      rw [loc_norm,le_div_iff₀ (Nat.cast_pos.mpr (width_pos _))]
      exact (Nat.le_ceil _).trans (not_le.mp
        (mt Critical.mem_box_norm.mpr hi)).le
    rw [coeff,front_zero hν le_rfl hR t (hu.trans (Collision.norm_le_radius _)),mul_zero]
  · apply mul_le_of_le_one_right (scale_pos ν t).le
    refine (front_le hν le_rfl hR t _).trans_eq ?_
    rw [Equator.Quiet.Profile.chord,zero_mul,zero_div,add_zero,gain_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
