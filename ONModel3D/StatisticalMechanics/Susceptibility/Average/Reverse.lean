module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Graph

/-! Reversing the prefix of a field path by the commutation of the holding
integrals, the angular version of disorder/charge.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open QuantumFieldTheory.SpinField.NonGaussian

namespace Transfer

variable {V E : Type} [DecidableEq V]

/-- End the prefix at the specified site. -/
def put (i : V) : Reading V →ₗ[ℝ] (V → Reading V) where
  toFun F x := if x = i then F else 0
  map_add' F G := by funext x; by_cases h : x = i <;> simp [h]
  map_smul' c F := by funext x; by_cases h : x = i <;> simp [h]

theorem put_apply (i : V) (F : Reading V) (x : V) :
    put i F x = if x = i then F else 0 := rfl

def load (f : V → ℝ) (F : Reading V) (x : V) : Reading V := f x • hold x F

variable [Fintype V]

/-- Sum the starting point against the field weights. -/
def out (f : V → ℝ) : (V → Reading V) →ₗ[ℝ] Reading V where
  toFun F := ∑ x, f x • F x
  map_add' F G := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_comm _ c]

omit [DecidableEq V] in
theorem out_apply (f : V → ℝ) (F : V → Reading V) (q : V → ℝ) :
    out f F q = ∑ x, f x * F x q := by
  change (∑ x, f x • F x) q = _
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]

theorem out_put (f : V → ℝ) (i : V) (F : Reading V) :
    out f (put i F) = f i • F := by
  change (∑ x, f x • put i F x) = _
  simp [put_apply, smul_ite]

theorem sum_put (F : V → Reading V) : ∑ i, put i (F i) = F := by
  funext x
  simp [Finset.sum_apply, put_apply]

variable [Fintype E] (g : Bridge.Graph V E)

theorem step_put (i : V) (F : Reading V) :
    step g (put i F) = ∑ y, g.jump i y • put y (hold y F) := by
  funext x
  simp only [step_apply, Finset.sum_apply, Pi.smul_apply, put_apply, apply_ite (hold x), map_zero,
    smul_ite, smul_zero]
  simp [Bridge.Prediction.jump_symm g i x]

/-- Reverse a finite prefix. The integration at the new start commutes with
every later one, including repeated visits to that same site. -/
theorem reverse (n : ℕ) (f : V → ℝ) (i : V) (G : Reading V) :
    out f (paths g n (put i (hold i G))) = paths g n (load f G) i := by
  induction n generalizing i G with
  | zero => simp
  | succ n ih =>
    rw [paths_succ_right, map_add, out_put, step_put, paths_succ, Pi.add_apply, step_apply]
    simp only [map_sum, map_smul, ih]
    refine congrArg ((f i • hold i G) + ·) (Finset.sum_congr rfl fun y _ =>
      congrArg (g.jump i y • ·) ?_)
    have he : load f (hold i G) = fun x => hold i (load f G x) := by
      funext x
      rw [load, load, map_smul, hold_comm]
    rw [he, paths_hold]

end Transfer

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
