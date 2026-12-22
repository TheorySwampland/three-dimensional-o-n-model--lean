module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Count
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control

/-! The true endpoints form a half-open rectangular window.
The initial row is bounded by a single enlarged box sum, and each
continuation to the opposite endpoint has cost at most the original
box density times a fixed constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing

open MeasureTheory Bridge Threshold
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal

def pole (D R : ℕ) : Site := Pi.single 0 (↑(D*R:ℕ):ℤ)

def Window (L R : ℕ) (z : Site) : Prop :=
  (-(R:ℤ) ≤ z 0 ∧ z 0 < R) ∧
    ∀ i, (-(↑((L+1)*R:ℕ):ℤ) ≤ z i ∧ z i < ↑((L+1)*R:ℕ))

def ends (Λ : Finset Site) (L R : ℕ) : Finset ↥Λ := by
  classical
  exact Finset.univ.filter (fun j => Window L R j.val)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ : Finset Site} {L R D : ℕ} {j a b : ↥Λ}
open scoped Classical

theorem mem_ends : j ∈ ends Λ L R ↔ Window L R j.val := by
  simp only [ends,Finset.mem_filter,Finset.mem_univ,true_and]

theorem window_of_box (hj : j.val ∈ box (L*R))
    (h : -(R:ℤ) ≤ j.val 0 ∧ j.val 0 < R) : j ∈ ends Λ L R := by
  refine mem_ends.mpr ⟨h,fun i => ?_⟩
  have he := (box_mem_iff _ _).mp hj i
  rw [Nat.succ_mul]
  omega

theorem ends_shift (ha : a.val = -pole D R) (hj : j ∈ ends Λ L R) :
    j.val-a.val ∈ box ((L+1+D)*R) := by
  rw [box_mem_iff,ha,sub_neg_eq_add,add_mul]
  intro i
  have ht := (mem_ends.mp hj).2 i
  simp only [pole,Pi.add_apply,Pi.single_apply]
  split <;> omega

local notation "g" => freeGraph betaChi_pos.le Λ

theorem initial_mass (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (ha : a.val = -pole D R) (L : ℕ) :
    (∑ j ∈ ends Λ L R, ∑' w, ordinary g 1 a j w) ≤
      ENNReal.ofReal (Critical.slidingConstant * (↑(L+1+D:ℕ):ℝ)^2 * boxSum ν R) := by
  exact (sum_ordinary_le hν zero_le_one le_rfl a (fun _ hj => ends_shift ha hj)).trans
    (ENNReal.ofReal_le_ofReal (NearLeg.box_multiple hν hR (by omega)))

theorem suffix_upper (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (hD : 2 ≤ D)
    (hb : b.val = pole D R) (hj : j ∈ ends Λ L R) :
    ENNReal.ofReal (response g 1 j b) ≤ ENNReal.ofReal (NearLeg.factor * boxDensity ν R) := by
  have hh := (mem_ends.mp hj).1.2
  have h : (R:ℝ) ≤ ‖b.val-j.val‖ := by
    have ht : R ≤ ((b.val-j.val) 0).natAbs := by
      have := Nat.mul_le_mul_right R hD
      rw [hb,Pi.sub_apply,pole,Pi.single_eq_same]
      omega
    exact (Nat.cast_le.mpr ht).trans (by simpa [Int.norm_eq_abs] using norm_le_pi_norm (b.val-j.val) 0)
  apply ENNReal.ofReal_le_ofReal
  refine (response_le_twoPoint hν le_rfl _ _).trans (NearLeg.point_near hν hR ?_)
  linarith only [h,norm_nonneg (b.val-j.val)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing
end
