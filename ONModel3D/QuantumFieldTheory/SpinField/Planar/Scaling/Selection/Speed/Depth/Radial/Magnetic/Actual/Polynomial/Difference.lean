module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Lipschitz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The dual output moment depends on the dual input and the
truncation and is uniform over all field requests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

open Filter Finset MeasureTheory Reference
open Update.Ring (Physical Step input)
open Update.Power (Pair demand output multiplier multiplier_nonneg difference)
open Update.Clip (order)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

def need (N J k : ℕ) := max (order (N+1) J) (order (N+1) k)

variable {N J k i : ℕ}

theorem input_le (h : i ≤ N) (k : ℕ) : input i k ≤ order N k :=
  (le_sup (f := fun d => input d k) (mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_max_right _ _)

theorem output_le (hi : i ∈ range N) (k : ℕ) : output (i+1) k ≤ order (N+1) k := by
  have := mem_range.mp hi
  exact max_le (input_le (by omega) _) (input_le (by omega) _)

theorem demand_le (hi : i ∈ range N) (J k : ℕ) : demand (i+1) J k ≤ need N J k := by
  have := mem_range.mp hi
  exact max_le_max (input_le (by omega) _) (output_le hi k)

variable {ν : ProbabilityMeasure Ω} {η e : ℝ}

theorem nonlinear_difference (hr : Physical ν η) (m N J k a : ℕ) (hN : 1 ≤ N)
    (hJ : 2 ≤ J) (hk : 2 ≤ k) (he : 0 < e) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p q : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
      {s : ℕ} {v w : Pair A s} {D E : ℝ},
      Step ν hc p q η → 0 < E → E ≤ D → D ≤ 1 →
      Update.Power.Bound p q (need N J k) k a e D v →
      Update.Power.Bound p q (need N J k) k a e E (w-v) →
      Update.Power.Bound q p J (order (N+1) k) (a+3*(N+1)) c (C*D*E)
        (pieces (nonlinear hc hp hq s) N w - pieces (nonlinear hc hp hq s) N v) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  choose c hc C hC h using fun i : Fin N =>
    Update.Power.result hr m (i.val+1) J k a (Nat.succ_pos _) (by omega) (by omega) he
  obtain ⟨j,_,hj⟩ := exists_min_image univ c univ_nonempty
  let P (i : Fin N) := multiplier (i.val+1) (C i)+1
  have hP (i : Fin N) : 0 < P i :=
    add_pos_of_nonneg_of_pos (multiplier_nonneg _ (hC i)) one_pos
  refine ⟨c j,hc j,∑ i, P i,sum_pos (fun i _ => hP i) univ_nonempty,?_⟩
  intro A _ _ _ _ p q K ht hp hq s v w D E hstep hE hD hu hv hw
  rw [pieces,pieces,← sum_sub_distrib,← Fin.sum_univ_eq_sum_range,sum_mul,sum_mul]
  refine Update.Power.Bound.sum (fun i hi => ?_) (by omega)
  have hi' := mem_range.mpr i.isLt
  have h₀ : 0 < demand (i.val+1) J k :=
    lt_of_lt_of_le ((by omega : 0 < (2:ℕ)).trans_le (Update.Ring.input_two (i.val+1) (show 0 < J by omega)))
      ((Update.Ring.input_le _ _).trans (le_max_left _ _))
  have hc' := difference (Update.Power.update_form ht hp hq s (i.val+1)) (by omega : 0 < J)
    h₀ (hC i) (fun _ hB _ hb => h i ht hp hq hstep hB hb) hE hD
    (hv.mono (demand_le hi' J k) le_rfl le_rfl le_rfl le_rfl)
    (hw.mono (demand_le hi' J k) le_rfl le_rfl le_rfl le_rfl)
  have hd := hE.trans_le hD
  refine hc'.mono le_rfl (output_le hi' k) (by omega) (hj i hi) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (pow_le_of_le_one hd.le hu (Nat.succ_ne_zero _)) (pow_nonneg hd.le _) (hP i).le) hE.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end
