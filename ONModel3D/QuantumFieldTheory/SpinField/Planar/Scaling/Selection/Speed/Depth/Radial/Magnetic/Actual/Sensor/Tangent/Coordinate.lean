module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Coordinate
import Mathlib.Tactic.Ring

/-! The first detector coefficient is unchanged by the normalized
coordinate substitution. It can be measured on any box containing
the original detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Tangent

open Reference Finset Module MvPowerSeries
open Meet.Reading (project)
open Recovery.Letter (Word)
open Letter.Period (StationaryCoordinates real_subst_derivative subst_constant)
open scoped Classical

variable {A X₀ ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] {N : ℕ}
    {b : Basis ι ℝ X₀} {P : Letter.Pattern A → MvPowerSeries ι ℝ}

omit [DecidableEq ι] [Fintype ι] in
theorem column_box (h : Letter.Projective P) (D : Detector A X₀)
    (hN : D.sites ⊆ box N) (i : ι) :
    Letter.column b D _ P i =
      ∑ w : Word A N, P ⟨box N,w⟩ * C (b.repr (D.test (project hN w)) i) := by
  rw [Letter.column_apply,← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := project (A := A) hN) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [← h hN x,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [(mem_filter.mp hw).2]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] {c : ℕ} {K : Channel c A} {q : Letters A}
    {G : ι → MvPowerSeries ι ℝ} (a : StationaryCoordinates K b P q G)

include a in
theorem first_change (f : MvPowerSeries ι ℝ) (j : ι) :
    coeff (Finsupp.single j 1) (subst a.inverse f) = coeff (Finsupp.single j 1) f := by
  rw [Letter.first_read,real_subst_derivative a.centered,map_sum]
  simp only [map_mul,subst_constant a.centered,← Letter.first_read,a.tangent,
    mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem slope (i j : ι) :
    coeff (Finsupp.single j 1) (Letter.column b a.detector _ P i) =
      if j = i then 1 else 0 := by
  have he := congrArg (coeff (Finsupp.single j 1)) (a.left i)
  rwa [first_change a,map_sub,coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero),
    sub_zero,coeff_index_single_X] at he

theorem detected (h : Letter.Projective P) (hN : a.detector.sites ⊆ box N)
    (z : ι → ℝ) (i : ι) :
    b.repr (∑ w : Word A N, (∑ j, z j * coeff (Finsupp.single j 1) (P ⟨box N,w⟩)) •
      a.detector.test (project hN w)) i = z i := by
  have h₁ (j : ι) := slope a i j
  simp_rw [column_box h a.detector hN,map_sum,coeff_mul_C] at h₁
  change b.coord i _ = _
  simp only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,h₁]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Tangent
end
