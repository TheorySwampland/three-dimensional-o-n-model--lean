module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Action

/-! Compute the moving posterior and next reading on the same finite trajectory truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel

open Filter Finset Meet Meet.Posterior
open Path.Series (trim trim_eq trim_series composition_eq)
open scoped Topology

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : FormalMultilinearSeries ℝ E E} {L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    {u : F} {N : ℕ}

variable {p : ℤ → FormalMultilinearSeries ℝ X (E × F)}

open FormalMultilinearSeries

open Substitution

def functional (p : ℤ → FormalMultilinearSeries ℝ X (E × F)) (i : ℤ) :=
  (ContinuousLinearMap.snd ℝ E F).compFormalMultilinearSeries (p i)

def response (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F))
    (p : ℤ → FormalMultilinearSeries ℝ X (E × F)) (i : ℤ) :=
  (L.compContinuousLinearMap (potential E F)).comp (Orbit.pair p i)

theorem through {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (r : FormalMultilinearSeries ℝ G H) (N : ℕ) :
    ∀ k, N+1 ≤ k → trim r N k = 0 := fun _ h => ite_eq_right (not_le.mpr h)

theorem at_zero (hz : ∀ i, p i 0 = 0) (i : ℤ) (N : ℕ) :
    (trim (Orbit.pair p i) N).sum 0 = 0 := by
  rw [← (trim_series (Orbit.pair p i) N).coeff_zero 0,trim_eq (Nat.zero_le _),pair_zero hz]
  rfl

theorem future_eval (p : ℤ → FormalMultilinearSeries ℝ X (E × F))
    (i : ℤ) (N : ℕ) (x : X) :
    ((trim (Orbit.pair p i) N).sum x).2.2 = (trim (functional p (i+1)) N).sum x := by
  rw [FormalMultilinearSeries.sum_of_finite _ (through _ _),
    FormalMultilinearSeries.sum_of_finite _ (through _ _),
    FormalMultilinearSeries.partialSum,FormalMultilinearSeries.partialSum,Prod.snd_sum]
  simp only [Prod.snd_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [trim_eq (Nat.le_of_lt_succ (mem_range.mp hk)),trim_eq (Nat.le_of_lt_succ (mem_range.mp hk))]
  rfl

theorem potential_series (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F))
    (hz : ∀ i, p i 0 = 0) (i : ℤ) (N : ℕ) :
    HasFPowerSeriesAt (fun x => (trim L N).sum ((trim (Orbit.pair p i) N).sum x).1.1)
      (((trim L N).compContinuousLinearMap (potential E F)).comp (trim (Orbit.pair p i) N)) 0 := by
  have hp : HasFPowerSeriesAt (trim L N).sum (trim L N)
      (potential E F ((trim (Orbit.pair p i) N).sum 0)) := by
    rw [at_zero hz,map_zero]
    exact trim_series _ _
  exact hp.compContinuousLinearMap.comp (trim_series _ _)

theorem response_eq (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F))
    (p : ℤ → FormalMultilinearSeries ℝ X (E × F)) (i : ℤ) {k : ℕ} (hk : k ≤ N) :
    ((trim L N).compContinuousLinearMap (potential E F)).comp (trim (Orbit.pair p i) N) k =
      response L p i k := by
  refine composition_eq ?_ (fun j hj => trim_eq (hj.trans hk))
  intro j hj
  apply ContinuousMultilinearMap.ext
  intro v
  change trim L N j (potential E F ∘ v) = L j (potential E F ∘ v)
  rw [trim_eq (hj.trans hk)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel
end
