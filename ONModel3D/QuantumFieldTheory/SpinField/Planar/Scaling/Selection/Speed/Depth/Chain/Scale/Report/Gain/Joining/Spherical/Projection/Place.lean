module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Place a distributed coordinate in selected child cells,
setting unselected cells to zero. Its weighted norm only sees the
displacement of a child from its own parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

variable {X Y I E : Type*} [Fintype X] [Fintype Y] [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def place (e : Y × I ↪ X) (a : Y → I → E) : X → E :=
  Function.extend e (fun p => a p.1 p.2) 0

omit [Fintype X] [Fintype Y] [Fintype I] [NormedSpace ℝ E] in
theorem place_on (e : Y × I ↪ X) (a : Y → I → E) (y : Y) (i : I) :
    place e a (e (y,i)) = a y i := e.injective.extend_apply _ _ _

omit [Fintype X] [Fintype Y] [Fintype I] [NormedSpace ℝ E] in
theorem place_off (e : Y × I ↪ X) (a : Y → I → E) {x : X} (hx : x ∉ Set.range e) :
    place e a x = 0 := Function.extend_apply' _ _ _ hx

def send (e : Y × I ↪ X) (R : Y → E →L[ℝ] (I → E)) : (Y → E) →L[ℝ] (X → E) :=
  ContinuousLinearMap.pi (Function.extend e
    (fun p => (ContinuousLinearMap.proj p.2).comp
      ((R p.1).comp (ContinuousLinearMap.proj p.1))) 0)

omit [Fintype X] in
theorem send_eq (e : Y × I ↪ X) (R : Y → E →L[ℝ] (I → E)) (a : Y → E) :
    send e R a = place e (fun y => R y (a y)) := by
  funext x
  rw [send,ContinuousLinearMap.pi_apply]
  by_cases hx : x ∈ Set.range e
  · obtain ⟨⟨y,i⟩,rfl⟩ := hx
    rw [e.injective.extend_apply,place_on]
    rfl
  rw [Function.extend_apply' _ _ _ hx,place_off _ _ hx]
  rfl

variable {C : ℝ} {R : Y → E →L[ℝ] (I → E)}

theorem send_bound (e : Y × I ↪ X) (hc : 0 ≤ C) (h : ∀ y, ‖R y‖ ≤ C) :
    ‖send e R‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun a =>
    (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ C * ‖a‖)).mpr fun x => ?_
  rw [send_eq]
  by_cases hx : x ∈ Set.range e
  · obtain ⟨⟨y,i⟩,rfl⟩ := hx
    rw [place_on]
    exact (norm_le_pi_norm _ _).trans (((R y).le_of_opNorm_le (h y) _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hc))
  rw [place_off _ _ hx,norm_zero]
  positivity

theorem send_weight (e : Y × I ↪ X) (hc : 0 ≤ C) (h : ∀ y, ‖R y‖ ≤ C)
    (r : X → ℝ) (s : Y → ℝ) (hs : ∀ y i, exp (r (e (y,i)) - s y) ≤ 2) :
    ‖conjugate (weight s) (weight r) (send e R)‖ ≤ 2*C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  obtain ⟨v,rfl⟩ := (weight (V := fun _ : Y => E) s).surjective a
  rw [intertwine]
  refine (pi_norm_le_iff_of_nonneg (by positivity :
    0 ≤ 2*C*‖weight s v‖)).mpr fun x => ?_
  rw [norm_weight,send_eq]
  by_cases hx : x ∈ Set.range e
  · obtain ⟨⟨y,i⟩,rfl⟩ := hx
    rw [place_on]
    have he : exp (r (e (y,i))) ≤ 2 * exp (s y) := by
      rw [← div_le_iff₀ (exp_pos _),← exp_sub]
      exact hs y i
    refine (mul_le_mul he ((norm_le_pi_norm _ _).trans ((R y).le_of_opNorm_le (h y) _))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (entry _ _ _) (by positivity)
  rw [place_off _ _ hx,norm_zero,mul_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
