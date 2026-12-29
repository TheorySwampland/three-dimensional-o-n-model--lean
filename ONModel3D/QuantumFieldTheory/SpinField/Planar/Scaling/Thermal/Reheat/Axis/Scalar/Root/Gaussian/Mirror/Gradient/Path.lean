module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Gradient.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Path

/-! Finite paths and sums use the thermal mirror seminorm at one
fixed reflection plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open Displacement (InBox step steps before steps_le origin_mem)
open Shell (mirror)

variable (b : Length.Band) {r s : ℕ}

theorem sum_le {ι : Type*} {S : Finset ι} {F : ι → Observable}
    (hF : ∀ i ∈ S, InBox (XY.freeState b) s (F i)) :
    mirror (XY.freeState b) (∑ i ∈ S, F i) s ≤ ∑ i ∈ S, mirror (XY.freeState b) (F i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mirror]
  | @insert i t hi ih =>
    have hFt : ∀ j ∈ t, InBox (XY.freeState b) s (F j) :=
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (add_le b (hF i (Finset.mem_insert_self _ _)) (InBox.sum hFt)).trans
      (add_le_add le_rfl (ih hFt))

theorem path_le {F : Site → Observable} (hF : ∀ u ∈ box r, InBox (XY.freeState b) s (F u))
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u ∈ box r, ∀ i, u + step i ∈ box r →
      mirror (XY.freeState b) (F (u + step i) - F u) s ≤ B)
    {u : Site} (hu : u ∈ box r) : mirror (XY.freeState b) (F u - F 0) s ≤ 3 * r * B := by
  have aux (j : ℕ) (v : Site) (hv : v ∈ box r) (hj : steps v = j) :
      mirror (XY.freeState b) (F v - F 0) s ≤ j * B := by
    induction j generalizing v with
    | zero =>
      by_cases h0 : v = 0
      · simp [h0,mirror]
      · obtain ⟨_,_,_,_⟩ := before hv h0
        omega
    | succ j ih =>
      by_cases h0 : v = 0
      · simpa [h0,mirror] using mul_nonneg (Nat.cast_nonneg (α := ℝ) (j+1)) hB
      obtain ⟨w,hw,he,i,hi⟩ := before hv h0
      have hprev := ih w hw (by omega)
      have hnext : mirror (XY.freeState b) (F v - F w) s ≤ B := by
        rcases hi with hi | hi
        · rw [← hi]
          exact h w hw i (hi.symm ▸ hv)
        · rw [← hi,← neg_sub (F (v + step i)) (F v)]
          simp only [mirror,Pi.neg_apply,neg_mul_neg]
          exact h v hv i (hi.symm ▸ hw)
      have heq : F v - F 0 = (F v - F w) + (F w - F 0) := (sub_add_sub_cancel _ _ _).symm
      rw [heq,Nat.cast_succ,add_mul,one_mul,add_comm (j * B)]
      exact (add_le b ((hF v hv).sub (hF w hw))
        ((hF w hw).sub (hF 0 (origin_mem _)))).trans (add_le_add hnext hprev)
  exact (aux _ _ hu rfl).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast steps_le hu) hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
