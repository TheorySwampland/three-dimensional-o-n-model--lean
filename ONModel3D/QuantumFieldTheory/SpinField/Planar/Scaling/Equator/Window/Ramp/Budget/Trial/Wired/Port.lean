module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Prune
import Mathlib.Tactic.Positivity

/-! Remove the exterior vertex for the ordinary one-arm estimate,
then pay for a possible visit to this vertex by its own comparison
row. The estimates use precisely the entrance radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port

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

open NonGaussian.Bridge.Chain.Signed (environment environment_jump)
open NonGaussian.Bridge (response_nonneg)
open Current.Twist.Row.Jump (mean)
open Filter

open Pair (graph)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
variable {q : Option ↥(box N) → ℝ} {x : ↥(box N)}
local notation "A₁" => outside (d+1) N
local notation "D₁" => environment (graph d N) q
local notation "P" => place N 0


open Plan.Scale (Growth State)
open Thermal.Length.Weak (fixed_nonneg)
variable {ν : State} {α C : ℝ}

theorem ordinary_root (ht : Current.BoundedTwist) :
    ∃ B : ℝ, 0 < B ∧ ∀ s d : ℕ, 1 ≤ s → 8*s ≤ d → ∀ᶠ N : ℕ in atTop,
      ∀ q : Option ↥(box N) → ℝ, 0 ≤ q → q ≤ 1 →
      (∀ i ∈ Pair.inner (8*s) N, q i = 1) →
      ∀ x : ↥(box N), some x ∈ Pair.inner (8*s) N → x.val ∉ box (4*s) →
      fixed (environment (environment (graph d N) q) (mute _)) (some x) (Pair.inner s N) *
        Wire.weight betaChi s ≤ B * ∑ z ∈ box (3*s),
          response (environment (graph d N) q) 1 (some x) (sample N z) := by
  obtain ⟨B,hB,h⟩ := ordinary ht
  refine ⟨B,hB,fun s d hs hd => ?_⟩
  filter_upwards [h s,eventually_ge_atTop d] with N hN he
  intro q hq hu hv x hx hi
  have hp := pin_le (outside (d+1) N) (freeGraph betaChi_pos.le (box N)) hq
    (Weak.left s N) (remote hd hx)
  refine (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)).trans ?_
  exact (hN (sources hs hd he hq hu hv hx hi)).trans
    (mul_le_mul_of_nonneg_left (comparison hd he hq hx) hB.le)

theorem uniform (a : Growth ν α C) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ Bound ν K := by
  obtain ⟨B,hB,h⟩ := ordinary_root ht
  obtain ⟨H,hH,f⟩ := Depletion.outer ht
  have hc := a.constant_pos
  refine ⟨343 * Real.sqrt C * (B+16*H),by positivity,?_⟩
  intro s d hs hd
  have hd' : 8*s ≤ d := by omega
  filter_upwards [h s d hs hd', f s (d+1) hs (by omega), eventually_ge_atTop d] with N hN hf hvol
  intro q hq hu hv u hx he
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  have hx' := edge hs hd' he
  have ho : none ∉ Pair.inner s N := by simp [Pair.inner]
  have hxs : some x ∉ Pair.inner s N :=
    fun h' => hx' (Cut.box_subset (by omega : s ≤ 4*s) (mem_inner.mp h'))
  let D := environment (graph d N) q
  have hp := prune D none _ ho _ hxs (Option.some_ne_none x)
  have hi := hN q hq hu hv x hx hx'
  have hr := hf q ⟨hq,hu,fun i hi => hv _ (mem_inner.mpr
    (Cut.box_subset (by omega : 4*s ≤ 8*s) hi))⟩
  have hj := attach D (box (3*s)) (sample N) (some x) none
    (show 0 ≤ Wire.weight betaChi s from Real.sqrt_nonneg _) hH.le hp hi hr
  have heq : mean (graph d N) q (sample N) (box (3*s)) (some x) =
      (∑ z ∈ box (3*s), response D 1 (some x) (sample N z)) / (box (3*s)).card := by
    unfold mean
    refine congrArg (· / ((box (3*s)).card:ℝ)) (sum_congr rfl fun y hy => ?_)
    have hl : q (sample N y) = 1 := hv _ (sample_near (hd'.trans hvol) hy)
    rw [Depletion.response_scale,hv _ hx,hl,Real.sqrt_one,one_mul,one_mul]
  rw [heq]
  exact normalize a hs (fixed_nonneg ..) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port
