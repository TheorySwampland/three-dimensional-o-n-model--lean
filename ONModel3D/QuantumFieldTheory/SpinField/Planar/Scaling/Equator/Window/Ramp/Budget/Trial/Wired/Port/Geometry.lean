module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Remove
import Mathlib.Tactic.Linarith

/-! The entry site is a genuine lattice site separated from the
exterior and from every test window. The same coordinates work
after removing the outer root. -/

@[expose] public section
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


@[simp] theorem mem_inner {t : ℕ} : some x ∈ Pair.inner t N ↔ x.val ∈ box t := by
  simp [Pair.inner]

theorem remote (hd : 8*s ≤ d) (hx : some x ∈ Pair.inner (8*s) N) : x ∉ A₁ := by
  intro he
  exact outside_iff.mp he (Cut.box_subset hd (mem_inner.mp hx))

theorem edge (hs : 1 ≤ s) (hd : 8*s ≤ d)
    (he : ∃ z, z ∉ Pair.inner (8*s) N ∧ (graph d N).jump z (some x) ≠ 0) :
    x.val ∉ box (4*s) := by
  obtain ⟨z,hz,h⟩ := he
  obtain ⟨i,j,hi,hj,hu⟩ := Remote.jump_sites betaChi_pos.le (π := oneRoot A₁) h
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

theorem sources (hs : 1 ≤ s) (hd : 8*s ≤ d) (hN : d ≤ N)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hv : ∀ i ∈ Pair.inner (8*s) N, q i = 1)
    (hx : some x ∈ Pair.inner (8*s) N) (he : x.val ∉ box (4*s)) :
    LocalSource s (pull A₁ q) x := by
  refine ⟨hs,by omega,?_,?_,?_,he,?_⟩
  · intro i
    by_cases hi : i ∈ A₁
    · exact (pull_on A₁ hi).ge
    rw [pull_off A₁ hi]
    exact hq _
  · exact (pull_le A₁ hq).trans (fun _ => hu _)
  · intro i hi
    have hi' := mem_inner.mpr (Cut.box_subset (by omega : 4*s ≤ 8*s) hi)
    rw [pull_off A₁ (remote hd hi'),hv _ hi']
  rw [pull_off A₁ (remote hd hx),hv _ hx]

theorem sample_near (hN : 8*s ≤ N) {z : Site} (hz : z ∈ box (3*s)) :
    some (P z) ∈ Pair.inner (8*s) N := by
  rw [mem_inner,place_eq (fun _ hu =>
    Cut.box_subset (by omega : 3*s ≤ N) (by rwa [zero_add])) _ hz,zero_add]
  exact Cut.box_subset (by omega : 3*s ≤ 8*s) hz

theorem comparison (hd : 8*s ≤ d) (hN : d ≤ N) (hq : 0 ≤ q)
    (hx : some x ∈ Pair.inner (8*s) N) :
    (∑ y ∈ box (3*s), response (environment G (pull A₁ q)) 1 x (P y)) ≤
      ∑ y ∈ box (3*s), response D₁ 1 (some x) (sample N y) :=
  sum_le_sum fun _ hy => row_le A₁ G hq (remote hd hx)
    (remote hd (sample_near (hd.trans hN) hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port
