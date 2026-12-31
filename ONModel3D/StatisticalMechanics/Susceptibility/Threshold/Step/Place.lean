module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Finite
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The wall radius may be a smaller fraction of the mesh than the
specified separation. The outer estimate is fixed before choosing this
fraction and the constants in the high-moment estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step

open PhaseDiagram Direction Determinant
open Synchronous (Reading)
open QuantumFieldTheory.SpinField
open Critical.Activation (neighborhood_box)
open Planar.Stress.Fixed.Construction.Displacement (differences)
open Planar.Scaling.Thermal
open Heated.Rigid.Truncate (high)

variable {β a A C D : ℝ} {R r B M J L d n p : ℕ} {ν : Law} {X : Reading}
    {x z : Site}

theorem outer (hR : 1 ≤ R) (hm : B+6 ≤ M) :
    neighborhood (box ((B+5)*R)) ⊆ box (M*R) := by
  refine (neighborhood_box _).trans (Critical.Cut.box_subset ?_)
  have h := Nat.mul_le_mul_right R hm
  rw [Nat.add_mul] at h ⊢
  omega

theorem Window.of_costs (hν : Detect.Row β (XY.freeState β))
    (h : Reference β (box ((B+5)*R)) ν) (hc : Moment.Control β n C)
    (hn : n ≤ r) (hr : 3 ≤ r) (hR : r ≤ R) (hp : 1 ≤ p)
    (hX : DependsOn X (box d : Set Site)) (hd : d < r)
    (hu : high β (4*p) X r ≤ A)
    (hv : ∀ k : Fin 2, ∀ I : List (Fin 3), I.length ≤ 2 →
      high β (4*p) (differences I (spin a k)) r ≤ D / (R:ℝ)^I.length) :
    Window β (box ((B+5)*R)) ν p R r (B*R) (C * max 1 (max A D)) a X := by
  have ht (x : Site) (hx : x ∈ box (B*R+1)) :
      move x (box (4*r)) ⊆ box ((B+5)*R) :=
    room (B := B+1) (Critical.Cut.box_subset (by rw [Nat.add_mul]; omega) hx) hR le_rfl
  refine ⟨by omega,one_le_mul_of_one_le_of_one_le hc.cost (le_max_left ..),?_,?_⟩
  · intro x hx k
    refine Prepared.of_high hν h hc hn (ht x hx) hp (spin_zero _ _) hr fun I hi => ?_
    exact (hv k I hi).trans (div_le_div_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) (by positivity))
  intro y hy
  refine Prepared.of_high hν h hc hn (ht y hy) hp hX hd fun I hi => ?_
  have hI : I = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hI,differences,List.length_nil,pow_zero,div_one]
  exact hu.trans ((le_max_left ..).trans (le_max_right ..))

theorem separation (hJ : 1 ≤ J) (hL : 2*J ≤ L)
    (hs : ((8*(R/J) : ℕ) : ℝ) < ‖x-z‖) :
    ((16*(R/L) : ℕ) : ℝ) < ‖x-z‖ := by
  have h : 2*(R/L) ≤ R/J := by
    rw [Nat.le_div_iff_mul_le hJ, mul_comm 2, mul_assoc]
    exact (Nat.mul_le_mul_left (R/L) hL).trans (Nat.div_mul_le_self _ _)
  exact lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hs

theorem Shifted.room {F : ℕ → Frame} {R d : ℕ → ℕ} {X : ℕ → Reading}
    (h : Determinant.Shifted F R d X) (hr : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hJ : 1 ≤ J) : ∀ᶠ i in Filter.atTop, d i < R i / J := by
  filter_upwards [h.small hr (by omega : 1 ≤ 2*J),
    (Grid.radius_grows hr hJ).eventually_ge_atTop 1] with i hi hl
  have hd : 2*d i ≤ R i / J := by
    rw [Nat.le_div_iff_mul_le hJ,mul_comm 2,mul_assoc]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2*J)).mp hi
  omega

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step
end
