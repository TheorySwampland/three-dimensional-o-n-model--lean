module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Jensen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Jensen's inequality charges the marked numerator to a single sparse joint experiment without a lower bound on any report probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Finset TreeJet WordJet PowerSeries
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {Q : Model Ω} {T : Kernel Ω Y} {P : Kernel Ω I} {V : Kernel Ω J}
    {k n p : ℕ} {γ δ η M H X Z : ℝ} {f : I → Direction} {g : J → Direction}

def numerator (Q : Model Ω) (P : Kernel Ω I) (T : Kernel Ω Y) (f : I → Direction)
    (H : ℝ) (o : Y) : Direction :=
  C ((Q.charge T o * H)⁻¹) * fiber Q P T f o

theorem normalize (Q : Model Ω) (T : Kernel Ω Y) (o : Y) (v : Direction)
    (hH : 0 < H) (k : ℕ) :
    Q.charge T o * testNorm k 1 (C ((Q.charge T o*H)⁻¹) * v) ≤
      H⁻¹ * testNorm k 1 v := by
  have h := Q.charge_nonneg T o
  refine (mul_le_mul_of_nonneg_left (scaled ..) h).trans ?_
  rcases h.eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
    exact mul_nonneg (by positivity) (apply_nonneg ..)
  rw [abs_of_nonneg (by positivity),mul_inv,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ hz.ne',one_mul]

theorem numerator_bound (hH : 0 < H)
    (hf : ∀ i, testNorm k 1 (f i) ≤ M * H) (Q : Model Ω) (T : Kernel Ω Y)
    (P : Kernel Ω I) (o : Y) :
    Q.charge T o * testNorm k 1 (numerator Q P T f H o) ≤
      M * ∑ i, Q.charge (T.join P) (o,i) * (1+testNorm k 1 (Q.tilt (T.join P) (o,i))) := by
  refine (normalize Q T o _ hH k).trans ?_
  rw [fiber,mul_sum]
  refine (mul_le_mul_of_nonneg_left (map_sum_le_sum ..) (inv_nonneg.mpr hH.le)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  have hq := Q.charge_nonneg (T.join P) (o,i)
  have hr := apply_nonneg (testNorm k 1) (Q.tilt (T.join P) (o,i))
  have he := mul_le_mul (le_add_of_nonneg_left zero_le_one) (hf i)
    (apply_nonneg ..) (add_nonneg zero_le_one hr)
  refine (mul_le_mul_of_nonneg_left ((scaled ..).trans (mul_le_mul_of_nonneg_left
    ((map_mul_le_mul ..).trans he) (abs_nonneg _))) (inv_nonneg.mpr hH.le)).trans_eq ?_
  rw [abs_of_nonneg hq]
  calc
    _ = H⁻¹ * H * (M * (Q.charge (T.join P) (o,i) *
        (1+testNorm k 1 (Q.tilt (T.join P) (o,i))))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hH.ne',one_mul]

theorem numerator_moment (hH : 0 < H) (hM : 0 ≤ M)
    (hf : ∀ i, testNorm k 1 (f i) ≤ M * H)
    (ht : ∀ o, 0 < Q.charge T o) (P : Kernel Ω I) (p : ℕ) :
    (∑ o, Q.charge T o * testNorm k 1 (numerator Q P T f H o)^p) ≤
      M^p * Q.price (T.join P) k p := by
  rw [Model.price,moment,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun o _ => ?_
  let u i := 1 + testNorm k 1 (Q.tilt (T.join P) (o,i))
  let v i := Q.charge (T.join P) (o,i)
  let z := ∑ i, v i * u i
  have hv i : 0 ≤ v i := Q.charge_nonneg ..
  have hu i : 0 ≤ u i := add_nonneg zero_le_one (apply_nonneg ..)
  have hz : 0 ≤ z := sum_nonneg fun i _ => mul_nonneg (hv i) (hu i)
  have he : z = Q.charge T o * (z/Q.charge T o) := by rw [mul_div_cancel₀ _ (ht o).ne']
  have hb := Probe.average (a := u) hv (Q.left T P o) he p
  simp only [abs_of_nonneg (div_nonneg hz (ht o).le),abs_of_nonneg (hu _)] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (pow_nonneg hM _))
  rw [mul_left_comm,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg ..) ?_ _) (ht o).le
  rw [← mul_div_assoc,le_div_iff₀ (ht o),mul_comm]
  exact numerator_bound hH hf Q T P o

theorem numerator_error (hH : 0 < H)
    (he : (∑ o, testNorm k 1 (fiber Q P T f o - fiber Q V T g o)) ≤ η) :
    (∑ o, Q.charge T o * testNorm k 1
      (numerator Q P T f H o - numerator Q V T g H o)) ≤ H⁻¹ * η := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hH.le))
  rw [mul_sum]
  exact sum_le_sum fun o _ => by
    rw [numerator,numerator,← mul_sub]
    exact normalize Q T o _ hH k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
