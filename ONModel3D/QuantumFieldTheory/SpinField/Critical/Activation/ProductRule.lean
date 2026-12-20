module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Rotation

/-! Ward differentiation with repeated affine factors.
Deleting the differentiated leg and its marked window leaves
positive projected multipliers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {T α : Type} [Fintype T] {k : ℕ} (e : Residual i j)

def omitLeg (p : Fin k → Leg T i j) (t : Fin k) :=
  partialWeight p (Finset.univ.erase t)

omit [Fintype T] in
theorem admissible_omit (p : Fin k → Leg T i j) (t : Fin k) :
    IsChargeWeight i j (omitLeg p t) := admissible_partial p _

theorem full_deriv (p : Fin k → Leg T i j) (r : ℝ) (η : PeriodicConfig N T) :
    HasDerivAt (fun s => multiplier (fullWeight p) (turn e s η))
      (∑ t, multiplier (omitLeg p t) (turn e r η) *
        ((p t).speed e * component i (p t).pos (turn e r η))) r := by
  have hd := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun t _ => (p t).deriv e r η)
  simpa only [multiplier_full,omitLeg,multiplier_partial,smul_eq_mul] using hd

namespace Table

variable [DecidableEq α] (P : Table α T i j k) (S : Finset α) (u : T)

def root (η : PeriodicConfig N T) : ℝ := component i u η * multiplier (P.added S) η

def marked (x : α) (t : Fin k) (η : PeriodicConfig N T) : ℝ :=
  (P x t).speed e * ((yy i u (P.site x t) η * multiplier (omitLeg (P x) t) η) *
    multiplier (P.added (S.erase x)) η)

def response (η : PeriodicConfig N T) : ℝ :=
  component e.val u η * multiplier (P.added S) η + ∑ x ∈ S, ∑ t, P.marked e S u x t η

omit [DecidableEq α] in
theorem continuous_root : Continuous (P.root S u) :=
  (continuous_component i u).mul (continuous_multiplier (P.admissible_added S))

theorem continuous_marked (x : α) (t : Fin k) : Continuous (P.marked e S u x t) :=
  (((continuous_yy i u _).mul (continuous_multiplier (admissible_omit (P x) t))).mul
    (continuous_multiplier (P.admissible_added _))).const_mul _

theorem continuous_response : Continuous (P.response e S u) :=
  ((continuous_component e.val u).mul (continuous_multiplier (P.admissible_added S))).add
    (continuous_finsetSum S fun x _ =>
      continuous_finsetSum _ fun t _ => P.continuous_marked e S u x t)

theorem root_deriv (r : ℝ) (η : PeriodicConfig N T) :
    HasDerivAt (fun t => P.root S u (turn e t η)) (P.response e S u (turn e r η)) r := by
  have hd := HasDerivAt.fun_finsetProd (u := S) (fun x _ => full_deriv e (P x) r η)
  have he := (transverse_deriv e u r η).fun_mul hd
  simp only [root,added,multiplier_prod]
  refine he.congr_deriv ?_
  simp only [response,marked,site,yy,added,multiplier_prod,smul_eq_mul,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => by ring

theorem variation [AddCommGroup T] (β : ℝ) (q : Site →+ T) (h : ℝ) :
    avg β q (homogeneous T e h) (P.response e S u) =
      h * avg β q (homogeneous T e h) (fun η => P.root S u η * total i η) :=
  field_variation e β q h (P.continuous_root S u) (P.continuous_response e S u)
    (P.root_deriv e S u)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
