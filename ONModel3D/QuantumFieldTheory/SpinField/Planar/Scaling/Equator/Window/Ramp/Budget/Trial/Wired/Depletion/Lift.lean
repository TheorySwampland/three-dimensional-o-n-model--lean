module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Mode

/-! Pull the depleted radii on the contracted graph back to
lattice sites. A test with one smaller patch uses exactly those
same edge strengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_comm)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length Thermal.Length.Weak
open Thermal.Length.Arrival (place place_eq)
open Critical

variable {s d N r t l : ℕ} {c z : Site} {A : Finset ↥(box N)} {K H M : ℝ}
local notation "G" => freeGraph betaChi_pos.le (box N)
local notation "G₁" => identify G (oneRoot A)
local notation "S" => Finset.image some (Weak.left s N)

open NonGaussian.Bridge.Chain.Signed (environment environment_jump)
variable {q : Option ↥(box N) → ℝ}
local notation "D₁" => environment G₁ q

open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Length.Weak.Exterior (edges)
open NonGaussian.Bridge (response_one)

def lifted (B : Finset ↥(box N)) (q : Option ↥(box N) → ℝ) :
    Option ↥(box N) → ℝ
  | none => q none
  | some x => q (oneRoot B x)

theorem lift_ready (h : Ready s q) (hd : 4*s < d) :
    Ready s (lifted (outside d N) q) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|x)
    · exact h.nonneg none
    exact h.nonneg (oneRoot (outside d N) x)
  · rintro (_|x)
    · exact h.upper none
    exact h.upper (oneRoot (outside d N) x)
  intro x hx
  have hu : x ∉ outside d N := fun he =>
    outside_iff.mp he (Cut.box_subset (by omega : 4*s ≤ d-1) hx)
  rw [lifted,oneRoot,ite_eq_right hu,h.near x hx]

variable {B : Finset ↥(box N)}
theorem lift_one (ha : A ⊆ B) :
    lifted B q ∘ oneRoot A = q ∘ oneRoot B := by
  funext x
  rw [Function.comp_apply,Function.comp_apply]
  by_cases hx : x ∈ A
  · rw [oneRoot,ite_eq_left hx,oneRoot,ite_eq_left (ha hx),lifted]
  rw [oneRoot,ite_eq_right hx,lifted]

theorem patch_graph (ha : A ⊆ B) :
    environment G₁ (lifted B q) = identify (environment G (q ∘ oneRoot B)) (oneRoot A) := by
  have e : environment G₁ (lifted B q) =
      identify (environment G (lifted B q ∘ oneRoot A)) (oneRoot A) := rfl
  rwa [lift_one ha] at e

theorem root_graph :
    environment (identify G (oneRoot B)) q =
      identify (environment G (q ∘ oneRoot B)) (oneRoot B) := rfl

theorem response_le (ha : A ⊆ B) {x : ↥(box N)} (hx : x ∉ B) :
    response (environment G₁ (lifted B q)) 1 none (some x) ≤
      response (environment (identify G (oneRoot B)) q) 1 none (some x) := by
  rw [patch_graph ha,root_graph,response_one,response_one]
  let g := environment G (q ∘ oneRoot B)
  let f : Option ↥(box N) → Option ↥(box N) := fun z => z.elim none (oneRoot B)
  have he (y : ↥(box N)) : oneRoot B y = f (oneRoot A y) := by
    by_cases h : y ∈ A
    · simp [oneRoot,h,ha h,f]
    rw [show oneRoot A y = some y from ite_eq_right h]
    rfl
  refine edges (identify g (oneRoot A)) (identify g (oneRoot B)) f
    (Function.Embedding.refl _) (fun _ => he _) (fun _ => he _) (fun _ => le_rfl)
    _ _ ?_
  intro θ
  change θ none / θ (oneRoot B x) = θ none / θ (some x)
  rw [oneRoot,ite_eq_right hx]

theorem row_le (ha : A ⊆ outside d N) (hd : 3*s < d) (hN : d ≤ N) :
    (∑ z ∈ box (3*s), response (environment G₁ (lifted (outside d N) q)) 1
      none (sample N z)) ≤
    ∑ z ∈ box (3*s), response (environment (identify G (oneRoot (outside d N))) q) 1
      none (sample N z) := by
  refine sum_le_sum fun z hz => response_le ha (x := place N 0 z) ?_
  intro h
  apply outside_iff.mp h
  rw [place_eq (fun _ hu => Cut.box_subset (by omega : 3*s ≤ N) (by rwa [zero_add])) _ hz,
    zero_add]
  exact Cut.box_subset (by omega : 3*s ≤ d-1) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
end
