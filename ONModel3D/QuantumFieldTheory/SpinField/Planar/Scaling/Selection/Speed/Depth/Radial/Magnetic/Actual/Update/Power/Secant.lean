module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Bound
import Mathlib.Tactic.Positivity

/-! A homogeneous polynomial along a line can be priced from its
values at the first few integers. The secant charge keeps a full
power of the increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power

open Finset Reference
open scoped Classical

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : E → F} {d : ℕ}

theorem Form.secant (h : Form d p) (v w : E) (t : ℝ) :
    p (v+t • w) - p v =
      ∑ j ∈ range d, t^(j+1) • extract d (j+1) (fun r => p (v+r • w)) := by
  let V := fun i : Bool => if i then v else w
  let r := fun i : Bool => if i then 0 else 1
  obtain ⟨L,hL⟩ := h.expand V r
  have he (t : ℝ) : p (v+t • w) = ∑ u, t^(∑ j, r (u j)) • L u := by
    simpa only [Fintype.sum_bool,V,r,ite_true,Bool.false_eq_true,ite_false,pow_zero,pow_one,one_smul]
      using hL t
  have hr (u : Fin d → Bool) : ∑ j, r (u j) ≤ d :=
    (sum_le_sum (g := fun _ => (1:ℕ)) (fun _ _ => by unfold r; split <;> omega)).trans_eq
      (by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one])
  have hf := recover (f := fun x => p (v+x • w)) hr L he
  have h₀ := hf 0
  rw [sum_range_succ'] at h₀
  simp only [zero_pow (Nat.succ_ne_zero _),zero_smul,sum_const_zero,zero_add,
    add_zero,pow_zero,one_smul] at h₀
  have h₁ := hf t
  simp only [sum_range_succ',pow_zero,one_smul] at h₁
  exact sub_eq_iff_eq_add.mpr (by rw [h₁,h₀])

def weightCost (m k : ℕ) := ∑ i ∈ range (m+1), |weight m k i|
def secantCost (d : ℕ) := ∑ j ∈ range d, weightCost d (j+1)

theorem weightCost_nonneg (m k : ℕ) : 0 ≤ weightCost m k := sum_nonneg fun _ _ => abs_nonneg _
theorem secantCost_nonneg (d : ℕ) : 0 ≤ secantCost d := sum_nonneg fun _ _ => weightCost_nonneg _ _

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s K k a : ℕ} {q z : Letters A} {δ D t : ℝ}

theorem coefficient (hK : 0 < K) {f : ℝ → Pair A s}
    (hf : ∀ i ∈ range (d+1), Bound q z K k a δ D (f i)) (j : ℕ) :
    Bound q z K k a δ (weightCost d j*D) (extract d j f) := by
  rw [weightCost,sum_mul]
  exact Bound.sum (fun i hi => (hf i hi).scale (weight d j i)) hK

theorem secant (hK : 0 < K) {P : E → Pair A s} (hp : Form d P) (v w : E)
    (ht : 0 < t) (ht' : t ≤ 1) (hD : 0 ≤ D)
    (hf : ∀ i ∈ range (d+1), Bound q z K k a δ D (P (v+(i:ℝ) • w))) :
    Bound q z K k a δ (t*(secantCost d*D)) (P (v+t • w) - P v) := by
  rw [hp.secant,secantCost,sum_mul,mul_sum]
  refine Bound.sum (fun j _ => ?_) hK
  have he := (coefficient hK (f := fun r => P (v+r • w)) hf (j+1)).scale (t^(j+1))
  refine he.mono le_rfl le_rfl le_rfl le_rfl (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (weightCost_nonneg _ _) hD))
  rw [abs_of_pos (pow_pos ht _),pow_succ']
  exact mul_le_of_le_one_right ht.le (pow_le_one₀ ht.le ht')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power
end
