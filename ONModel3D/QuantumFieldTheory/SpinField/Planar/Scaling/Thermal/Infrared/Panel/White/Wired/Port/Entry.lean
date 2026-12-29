module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Port.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Prune
import Mathlib.Tactic.Positivity

/-! At first entrance the source remains in the intact collar. Removing
the exterior gives the ordinary estimate on the very same row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Port

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian.Bridge (freeGraph response response_comm)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length Thermal.Length.Weak
open Thermal.Length.Arrival (place place_eq)
open Critical

variable {s d N r t l : ℕ} {c z : Site} {A : Finset ↥(box N)} {K H M : ℝ}
variable (β : Length.Band)

open NonGaussian.Bridge.Chain.Signed (environment environment_jump)
open NonGaussian.Bridge (response_nonneg)
open Current.Twist.Row.Jump (mean)
open Filter

open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Trial.Wired.Port
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
variable {q : Option ↥(box N) → ℝ} {x : ↥(box N)}
local notation "A₁" => outside (d+1) N
local notation "P" => place N 0


theorem entrance (hs : 1 ≤ s) (hd : 8*s ≤ d)
    (he : ∃ z, z ∉ Trial.Wired.Pair.inner (8*s) N ∧ (graph β d N).jump z (some x) ≠ 0) :
    x.val ∉ box (4*s) := by
  obtain ⟨z,hz,h⟩ := he
  obtain ⟨i,j,hi,hj,hu⟩ := Remote.jump_sites (in_band β.property).1.le (π := oneRoot A₁) h
  have hj' : j = x := by
    unfold oneRoot at hj
    split at hj
    · contradiction
    exact Option.some.inj hj
  subst j
  intro hx
  have hi' : i.val ∈ box (8*s) := by
    have hp := mem_box_norm.mp hx
    rw [mem_box_norm]
    push_cast at hp ⊢
    linarith only [hu,hp,norm_le_norm_sub_add i.val x.val,
      show (1:ℝ) ≤ s by exact_mod_cast hs]
  have hr := mem_inner.mpr hi'
  have hv : oneRoot A₁ i = some i := ite_eq_right (remote hd hr)
  rw [← hi,hv] at hz
  exact hz hr

private theorem compare_rows (hd : 8*s ≤ d) (hN : d ≤ N) (hq : 0 ≤ q)
    (hx : some x ∈ Trial.Wired.Pair.inner (8*s) N) :
    (∑ y ∈ box (3*s), response (environment (freeGraph (in_band β.property).1.le (box N)) (pull A₁ q)) 1 x (P y)) ≤
      ∑ y ∈ box (3*s), response (environment (graph β d N) q) 1 (some x) (Thermal.Length.Weak.sample N y) :=
  sum_le_sum fun _ hy => row_le A₁ (freeGraph (in_band β.property).1.le (box N)) hq (remote hd hx)
    (remote hd (sample_near (hd.trans hN) hy))

theorem ordinary_root (ht : Current.BoundedTwist) :
    ∃ B : ℝ, 0 < B ∧ ∀ (β : Length.Band) (s d : ℕ), 1 ≤ s → 8*s ≤ d → ∀ᶠ N : ℕ in atTop,
      ∀ q : Option ↥(box N) → ℝ, 0 ≤ q → q ≤ 1 →
      (∀ i ∈ Trial.Wired.Pair.inner (8*s) N, q i = 1) →
      ∀ x : ↥(box N), some x ∈ Trial.Wired.Pair.inner (8*s) N → x.val ∉ box (4*s) →
      fixed (environment (environment (graph β d N) q) (mute _)) (some x) (Trial.Wired.Pair.inner s N) *
        Wire.weight β s ≤ B * ∑ z ∈ box (3*s),
          response (environment (graph β d N) q) 1 (some x) (Thermal.Length.Weak.sample N z) := by
  obtain ⟨B,hB,h⟩ := ordinary ht
  refine ⟨B,hB,fun β s d hs hd => ?_⟩
  filter_upwards [h β s,eventually_ge_atTop d] with N hN he
  intro q hq hu hv x hx hi
  have hp := pin_le (outside (d+1) N) (freeGraph (in_band β.property).1.le (box N)) hq
    (Weak.left s N) (remote hd hx)
  refine (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)).trans ?_
  exact (hN (sources hs hd he hq hu hv hx hi)).trans
    (mul_le_mul_of_nonneg_left (compare_rows β hd he hq hx) hB.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Port
end
