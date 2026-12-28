module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Energy
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Positivity of the free Hamiltonian in folded coordinates

A bond and its reflected copy give one product of sums and one
product of oriented differences for each color. Nearest-neighbor
bonds cannot cross a site plane without meeting it.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY.Current (internalBonds mem_internal)
open scoped InnerProductSpace

theorem positive_pair {x y : Site} (hx : 0 ≤ x 0) (hy : 0 ≤ y 0) (i : Fin 2) :
    Positive (leg i x * leg i y + leg i (M x) * leg i (M y)) := by
  have h := Positive.smul (show 0 ≤ (1:ℝ)/2 by norm_num)
    (((Positive.plus i x).mul (Positive.plus i y)).add
      ((Positive.minus i x hx).mul (Positive.minus i y hy)))
  convert h using 1
  unfold plus minus
  split <;> funext ω <;>
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply] <;> ring

theorem positive_bond (e : LatticeBond) (i : Fin 2) :
    Positive (leg i e.1 * leg i (target e) + leg i (M e.1) * leg i (M (target e))) := by
  have hz : e.1 0 ≤ target e 0 ∧ target e 0 ≤ e.1 0 + 1 := by
    simp only [target, Pi.add_apply, Pi.single_apply]
    split <;> omega
  by_cases hx : 0 ≤ e.1 0
  · exact positive_pair hx (hx.trans hz.1) i
  have h := positive_pair (x := M e.1) (y := M (target e))
    (by rw [M_zero]; omega) (by rw [M_zero]; omega) i
  rw [M_M, M_M, add_comm] at h
  exact h

def product (x y : Site) := leg 0 x * leg 0 y + leg 1 x * leg 1 y

theorem product_comm (x y : Site) : product x y = product y x := by
  rw [product, product, mul_comm (leg 0 x), mul_comm (leg 1 x)]

theorem product_eq (x y : Site) (ω : SpinConfiguration 2) :
    product x y ω = XY.re (XY.point (ω x) / XY.point (ω y)) := by
  rw [← XY.inner_eq, PiLp.inner_apply]
  erw [Fin.sum_univ_two]
  simp only [product, leg, Real.inner_apply, Pi.mul_apply, Pi.add_apply]

def reflectEdge (e : LatticeBond) : LatticeBond :=
  (if e.2 = 0 then M (target e) else M e.1, e.2)

theorem reflect_target (e : LatticeBond) :
    target (reflectEdge e) = if e.2 = 0 then M e.1 else M (target e) := by
  funext i
  by_cases hj : e.2 = 0 <;> by_cases hi : i = 0 <;>
    simp [target, reflectEdge, M_apply, Pi.single_apply, hj, hi]

@[simp] theorem reflect_twice (e : LatticeBond) : reflectEdge (reflectEdge e) = e := by
  have he : (reflectEdge e).2 = e.2 := rfl
  apply Prod.ext
  · change (if (reflectEdge e).2 = 0 then M (target (reflectEdge e))
      else M (reflectEdge e).1) = _
    rw [he, reflect_target]
    by_cases h : e.2 = 0 <;> simp [h, reflectEdge]
  · rfl

theorem reflect_mem {e : LatticeBond} :
    reflectEdge e ∈ internalBonds (box n) ↔ e ∈ internalBonds (box n) := by
  rw [mem_internal, mem_internal, reflect_target]
  by_cases h : e.2 = 0 <;> simp [reflectEdge, h, M_mem, and_comm]

theorem sum_reflect (n : ℕ) :
    (∑ e ∈ internalBonds (box n), product (M e.1) (M (target e))) =
      ∑ e ∈ internalBonds (box n), product e.1 (target e) := by
  refine Finset.sum_bij (fun e _ => reflectEdge e) (fun _ h => reflect_mem.mpr h)
    (fun _ _ _ _ h => Function.Involutive.injective reflect_twice h) ?_ ?_
  · intro e he
    exact ⟨reflectEdge e, reflect_mem.mpr he, reflect_twice e⟩
  · intro e _
    rw [reflect_target]
    by_cases h : e.2 = 0
    · rw [ite_eq_left h, product_comm]
      simp [reflectEdge,h]
    · simp [reflectEdge,h]

def exponent (n : ℕ) :=
  betaChi • ∑ e ∈ internalBonds (box n), product e.1 (target e)

theorem exponent_positive (n : ℕ) : Positive (exponent n) := by
  let A := ∑ e ∈ internalBonds (box n), product e.1 (target e)
  have h : Positive (A+A) := by
    unfold A
    conv => arg 1; rhs; rw [← sum_reflect]
    rw [← Finset.sum_add_distrib]
    refine Positive.sum fun e _ => ?_
    unfold product
    rw [add_add_add_comm]
    exact (positive_bond e _).add (positive_bond e _)
  have hh := Positive.smul (show 0 ≤ (1:ℝ)/2 by norm_num) h
  have he : (1/2:ℝ) • (A+A) = A := by
    rw [← two_smul ℝ, smul_smul]
    norm_num
  rw [he] at hh
  exact hh.smul NonGaussian.Threshold.betaChi_pos.le

theorem exponent_eq (n : ℕ) (ω : SpinConfiguration 2) :
    exponent n ω = Even.energy (box n) (XY.point ∘ ω) := by
  simp only [exponent, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum, Even.energy,
    product_eq, Function.comp_apply]

theorem weight_exp (n : ℕ) (η : Pattern 2 (box n)) :
    ONModel3D.weight betaChi (box n) 0 η =
      Real.exp (exponent n (fillRegion (box n) (exterior 0) η)) := by
  let o : ↥(box n) := ⟨0, origin_mem n⟩
  have hw := WallGate.induced_weight betaChi o (Finset.Subset.refl (box n)) η
  rw [← WallGate.Hole.kept_weight o (Finset.Subset.refl (box n)),
    WallGate.Hole.kept_full] at hw
  rw [exponent_eq, ← Even.siteWeight_eq]
  refine hw.symm.trans ?_
  refine congrArg (Even.siteWeight (box n)) (funext fun i => ?_)
  rw [Function.comp_apply, fillRegion, dite_eq_left i.property]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
