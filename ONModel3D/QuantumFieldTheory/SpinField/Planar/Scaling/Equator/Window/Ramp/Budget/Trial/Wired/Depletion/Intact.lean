module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Field
import Mathlib.Tactic.Linarith

/-! The local step rule and the cap at the field interface are
preserved under arbitrary exterior depletion. -/

@[expose] public section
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

structure Ready (s : ℕ) (q : Option ↥(box N) → ℝ) : Prop where
  nonneg : 0 ≤ q
  upper : q ≤ 1
  near : ∀ x : ↥(box N), x.val ∈ box (4*s) → q (some x) = 1

variable (h : Far s d A c) (r₀ : Ready s q)

include h in
theorem away {x : ↥(box N)} (hx : x.val ∈ box (4*s)) : oneRoot A x = some x := by
  refine ite_eq_right fun hm => ?_
  have he := mem_box_norm.mp hx
  push_cast at he
  linarith only [he,h.away x hm,show 40 * (s:ℝ) ≤ d by exact_mod_cast h.large,
    show 0 < (s:ℝ) from Nat.cast_pos.mpr h.positive]

include h in
theorem local_step : Local D₁ (position c) none S s := by
  refine ⟨h.reach.inner,h.reach.outer,fun i j hij hj => h.reach.step i j ?_ hj⟩
  intro hz
  exact hij (by rw [environment_jump,hz,mul_zero])

include h r₀ in
theorem local_arm (hc : Cap H N) : Arm D₁ (position c) S betaChi H s := by
  intro y hy hy'
  refine le_trans ?_ (h.arm hc y hy hy')
  refine fixed_embedding D₁ G₁ (Function.Embedding.refl _) (Function.Embedding.refl _)
    (fun _ => rfl) (fun _ => rfl) ?_ (fun _ h => h) y
  intro e
  exact ((G₁).weaken_mono r₀.upper e).trans_eq (congrFun (G₁).weaken_one e)

include h r₀ in
theorem clear (hs : l*t ≤ s) (hz : z ∈ zone s t) :
    Linear.Clear (q ∘ oneRoot A) z (l*t) := by
  refine ⟨fun _ => r₀.nonneg _,fun _ => r₀.upper _,fun _ hv =>
    Cut.box_subset h.room (Remote.zone_add hs hz hv),?_⟩
  intro x hx
  have hh : x.val ∈ box (4*s) := by
    have he := Remote.zone_add hs hz hx
    rwa [add_sub_cancel] at he
  rw [Function.comp_apply,away h hh]
  exact r₀.near x hh

include h r₀ in
theorem full {x : Option ↥(box N)} (hx : position c x ∈ box (3*s)) : q x = 1 := by
  cases x with
  | none =>
    have hi : ‖c‖ ≤ ((3*s:ℕ):ℝ) := mem_box_norm.mp hx
    push_cast at hi
    linarith only [h.separated,hi,Nat.cast_nonneg (α := ℝ) s]
  | some x => exact r₀.near x (Cut.box_subset (by omega : 3*s ≤ 4*s) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
