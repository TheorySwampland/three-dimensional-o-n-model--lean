module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Partner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Erase

/-! Contract a disjoint set of vertices. An upper bound for the
one-arm response controls the loss of ordinary two-point estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread

open NonGaussian.Bridge
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length.Weak (oneRoot_bound response_eq_fixed)
open Thermal.Length.Weak.Exterior (project identified_mono)
open Current.Twist.Row.Label.Diagonal (Local)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I] {G : NonGaussian.Bridge.Graph I E}
    {D B : Finset α} {P : α → I} {K g b : ℝ} {S : Finset I}

theorem of_fixed (h : Local G 1 D P B K g b)
    (hu : ∀ i ∈ D, P i ∉ S)
    (hp : ∀ i ∈ D, 0 < fixed G (P i) S)
    (hr : ∀ i ∈ D, ∀ j ∈ D, fixed G (P i) S ≤ K * fixed G (P j) S)
    (hb : ∀ i ∈ D, ∀ j ∈ D, fixed G (P i) S * fixed G (P j) S ≤ (K-1) * g) :
    Lift G (identify G (oneRoot S)) D P (fun i => some (P i)) none K := by
  have he (i) (hi : i ∈ D) : oneRoot S (P i) = some (P i) := ite_eq_right (hu i hi)
  have hm (i) (hi : i ∈ D) :
      response (identify G (oneRoot S)) 1 none (some (P i)) = fixed G (P i) S := by
    rw [response_comm, ← response_eq_fixed, he i hi]
  constructor
  · exact fun _ hi _ hj heq => h.injective (h.inside hi) (h.inside hj) (Option.some.inj heq)
  · intro i hi
    rw [hm i hi]
    exact hp i hi
  · intro i hi j hj
    rw [hm i hi, hm j hj]
    exact hr i hi j hj
  · intro i hi j hj
    rw [← he i hi, ← he j hj, response_one, response_one]
    exact project G (oneRoot S) _ _ (fun _ => rfl)
  · intro i hi j hj
    refine (oneRoot_bound G S (P i) (P j) (hu i hi) (hu j hj)).trans ?_
    have hw := (hb j hj i hi).trans (mul_le_mul_of_nonneg_left
      (h.lower i (h.inside hi) j (h.inside hj)) (sub_nonneg.mpr h.one))
    linarith only [hw]
  · intro i hi u hu v hv
    rw [← he u hu, ← he v hv, ← he i hi]
    exact identified_mono G (oneRoot S) _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
