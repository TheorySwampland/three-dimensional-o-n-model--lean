module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Pairing

/-! The support of the observable may occupy the entire displacement
box. The cost of replacing a centered lattice derivative by a forward
secant is quadratic in the relative displacement before division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Displacement (InBox step central rate cost)
open Selection.Observation.Estimate.Discrete (Raw)
open QFTInfra.LatticeMaximalCorrelation (shift incr shift_sub shift_shift shift_zero)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s : ℕ} {X : Observable} {U : Raw}

def stride (r : ℕ) (i : Fin 3) : Site := Pi.single i (r:ℤ)

theorem stride_mem (r : ℕ) (i : Fin 3) : stride r i ∈ box r := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
  intro j
  by_cases h : j = i
  · subst j
    simp [stride]
  · simp [stride,Pi.single_eq_of_ne h]

def jump (U : Raw) (j : Fin 3) (r : ℕ) : Observable :=
  ∑ i : Fin 3, incr (stride r i) (fun σ => U σ i j)

private theorem expansion (r : ℕ) (i : Fin 3) (X : Observable) :
    incr (stride r i) X - (r:ℝ) • central i X =
      Displacement.remainder (stride r i) X +
        ((r:ℝ)/2) • shift (-step i) (incr (step i) (incr (step i) X)) := by
  have hl : Displacement.linearPart (stride r i) X = (r:ℝ) • incr (step i) X := by
    rw [Displacement.linearPart,Finset.sum_eq_single i]
    · simp [stride]
    · intro j _ h
      simp [stride,Pi.single_eq_of_ne h]
    · simp
  rw [Displacement.remainder,hl,Displacement.central_eq]
  let Y := incr (step i) X
  have he : shift (-step i) (incr (step i) Y) = Y - shift (-step i) Y := by
    rw [incr,shift_sub,shift_shift,neg_add_cancel,shift_zero]
  rw [he,incr]
  module

theorem stride_error (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hr : 0 < r) (hs : 8*r ≤ s) (i : Fin 3) :
    mirror ν (incr (stride r i) X - (r:ℝ) • central i X) s ≤
      2*cost*((r:ℝ)/s)^2 * mirror ν X (s/2) := by
  have hn := Displacement.negative_mem i
  have hn' : -step i ∈ box r :=
    mem_box_norm.mpr ((mem_box_norm.mp hn).trans (by exact_mod_cast hr))
  have hu := stride_mem r i
  have hl := (hX.remainder hν hr hu).enlarge (by omega : r+r ≤ s)
  have hm := (((hX.difference hν i).difference hν i).move hν hn).enlarge
    (by omega : r+1+1+1 ≤ s)
  rw [expansion]
  refine (Displacement.add_le hν hl (hm.smul _)).trans ?_
  rw [Shell.mirror_smul,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)/2)]
  refine (add_le_add (Displacement.error_le hν hX hr hs hu)
    (mul_le_mul_of_nonneg_left (Displacement.second hν hX hr hs hn' i i)
      (by positivity : 0 ≤ (r:ℝ)/2))).trans ?_
  rw [← mul_assoc _ _ (mirror ..),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (mirror_nonneg ..)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold cost
  rw [div_pow,div_pow]
  have h : (r:ℝ)/2 ≤ 9*r^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ rate ^ 2 / (s:ℝ) ^ 2 by positivity)
  refine (add_le_add le_rfl hh).trans_eq ?_
  ring

theorem jump_local (hν : IsFreeBoundaryState betaChi ν)
    (hU : ∀ i j, InBox ν r (fun σ => U σ i j)) (j : Fin 3) :
    InBox ν (r+r) (jump U j r) :=
  InBox.sum fun i _ =>
    ((hU i j).move hν (stride_mem r i)).sub ((hU i j).enlarge (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
