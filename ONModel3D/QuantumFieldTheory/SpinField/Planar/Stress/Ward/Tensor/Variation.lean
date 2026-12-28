module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Pair

/-!
# Spectator variations of a finite magnetic pair

The affine change of configuration duplicates the first point.
A velocity at a spectator is carried to exactly the corresponding
velocity after insertion of the extra leg.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Single (Killing localAction)
open scoped Topology ContDiff

namespace StressAction

variable {n : ℕ}

open Insertion.Radial (Index coefficient dir)
open Fixed.Shell.Visitor (labels)

variable {K : Kernel 2} {Δ B t : ℝ} {y : Config 2 (n+1)}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

def duplicate (n : ℕ) : Config 2 (n+1) →L[ℝ] Config 2 (n+2) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (n+1) => Point 2) ((Fin.cons (0 : Fin (n+1)) id :
      Fin (n+2) → Fin (n+1)) i)

theorem duplicate_apply (u : Config 2 (n+1)) : duplicate n u = Fin.cons (u 0) u := by
  funext i
  cases i using Fin.cases <;> simp [duplicate]

theorem duplicate_single (j : Fin n) (x : Point 2) :
    duplicate n (Pi.single j.succ x) = Pi.single j.succ.succ x := by
  rw [duplicate_apply]
  funext i
  cases i using Fin.cases <;> simp [Pi.single_apply]

theorem points_derivative (t : ℝ) (y : Config 2 (n+1)) (i : Index) :
    HasFDerivAt (fun z => pairPoints t z i) (duplicate n) y := by
  have he : (fun z : Config 2 (n+1) => pairPoints t z i) =
      fun z => duplicate n z + pairPoints t 0 i := by
    funext z j
    rw [duplicate_apply]
    cases j using Fin.cases with
    | zero => simp [pairPoints, Multiple.pair]
    | succ j =>
      cases j using Fin.cases <;> simp [pairPoints, Multiple.pair, Fin.tail, sub_eq_add_neg]
  rw [he]
  exact (duplicate n).hasFDerivAt.add_const _

theorem points_succ (t : ℝ) (y : Config 2 (n+1)) (i : Index) (j : Fin n) :
    pairPoints t y i j.succ.succ = y j.succ := by
  simp only [pairPoints, Multiple.pair, Fin.cons_succ, Fin.tail]

theorem pair_action (A : Tensor) (l : Fin n → Fin 2)
    (hd : ∀ i : Index, DifferentiableAt ℝ (K (n+2) (labels l i)) (pairPoints t y i))
    (Δ B : ℝ) (V : Point 2 → Point 2) (j : Fin n) :
    localAction Δ (pairValue K Δ B t A l) y V j.succ =
      ∑ i : Index, coefficient Δ B t A i *
        localAction Δ (K (n+2) (labels l i)) (pairPoints t y i) V j.succ.succ := by
  let f (i : Index) (z : Config 2 (n+1)) := K (n+2) (labels l i) (pairPoints t z i)
  have hf (i : Index) : HasFDerivAt (f i)
      ((fderiv ℝ (K (n+2) (labels l i)) (pairPoints t y i)).comp (duplicate n)) y :=
    (hd i).hasFDerivAt.comp y (points_derivative t y i)
  have he : fderiv ℝ (pairValue K Δ B t A l) y =
      ∑ i : Index, coefficient Δ B t A i • fderiv ℝ (f i) y := by
    change fderiv ℝ (fun z => ∑ i : Index, coefficient Δ B t A i * f i z) y = _
    rw [fderiv_fun_sum (A := fun i z => coefficient Δ B t A i * f i z)
      (fun i _ => (hf i).differentiableAt.const_mul _)]
    exact Finset.sum_congr rfl fun i _ => fderiv_const_mul (hf i).differentiableAt _
  unfold localAction
  rw [he, sum_apply, pairValue, Finset.mul_sum (Finset.univ : Finset Index),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, smul_eq_mul, (hf i).fderiv, ContinuousLinearMap.comp_apply,
    duplicate_single, points_succ]
  ring

end StressAction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
