module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Definition
import Mathlib.Tactic.Linarith

/-! The local collar remains intact for the ordinary source after
the wired exterior is removed. -/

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

variable {p : ↥(box N) → ℝ} {x : ↥(box N)}
local notation "D" => environment G p
local notation "S" => Weak.left s N
local notation "P" => place N 0


structure LocalSource (s : ℕ) (p : ↥(box N) → ℝ) (x : ↥(box N)) : Prop where
  positive : 1 ≤ s
  room : 4*s ≤ N
  nonneg : 0 ≤ p
  upper : p ≤ 1
  near : ∀ y : ↥(box N), y.val ∈ box (4*s) → p y = 1
  away : x.val ∉ box (4*s)
  live : p x = 1

namespace LocalSource

variable (h : LocalSource s p x)
include h

theorem frame : Local D Subtype.val x S s := by
  refine ⟨fun _ hi => mem_left.mp hi,?_,fun i j hij _ => Linear.step_norm (hb := betaChi_pos.le) ?_⟩
  · exact fun hi => h.away (Cut.box_subset (by omega : 3*s ≤ 4*s) hi)
  intro hz
  exact hij (by rw [environment_jump,hz,mul_zero])

theorem arm (hc : Cap H N) : Arm D Subtype.val S betaChi H s := by
  intro y hy _
  refine le_trans ?_ (hc s h.positive y S ?_)
  · refine fixed_embedding D G (Function.Embedding.refl _) (Function.Embedding.refl _)
      (fun _ => rfl) (fun _ => rfl) ?_ (fun _ hi => hi) y
    intro e
    exact ((G).weaken_mono h.upper e).trans_eq (congrFun (G).weaken_one e)
  intro i hi
  have hm := norm_le_norm_sub_add y.val i.val
  rw [norm_sub_rev] at hm
  linarith only [hy,hm,mem_box_norm.mp (mem_left.mp hi)]

theorem clear (hs : l*t ≤ s) (hz : z ∈ zone s t) : Linear.Clear p z (l*t) := by
  refine ⟨h.nonneg,h.upper,fun _ hv =>
    Cut.box_subset h.room (Remote.zone_add hs hz hv),?_⟩
  intro i hi
  apply h.near
  have he := Remote.zone_add hs hz hi
  rwa [add_sub_cancel] at he

theorem outside (hs : l*t ≤ s) (hz : z ∈ zone s t) : x.val-z ∉ box (l*t) := by
  intro hu
  apply h.away
  have hv := Remote.zone_add hs hz hu
  rwa [add_sub_cancel] at hv

theorem row (hz : z ∈ zone s t) :
    mean G p (id ∘ place N z) (box (3*t)) x =
      Real.sqrt (p x) * (Weak.row D P x z (3*t) / (box (3*t)).card) := by
  rw [mean,Weak.row,← mul_div_assoc,mul_sum]
  refine congrArg (· / ((box (3*t)).card:ℝ)) (sum_congr rfl fun y hy => ?_)
  have he : (place N z y).val = z+y :=
    place_eq (fun _ hu => Cut.box_subset (by have := h.room; omega : 3*s ≤ N)
      (zone_mem hz hu)) _ hy
  have hh : (place N z y).val ∈ box (3*s) := by rw [he]; exact zone_mem hz hy
  have hp : place N z y = P (z+y) := by simp only [place,zero_add]
  have hx : p (place N z y) = 1 := h.near _ (Cut.box_subset (by omega : 3*s ≤ 4*s) hh)
  rw [Function.comp_apply,id_eq,Depletion.response_scale,hx,Real.sqrt_one,mul_one,hp]

end LocalSource
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port
