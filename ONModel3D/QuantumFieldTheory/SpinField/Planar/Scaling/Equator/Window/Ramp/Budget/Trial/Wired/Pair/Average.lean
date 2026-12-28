module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Back at the common charged root

The average over two independent ordinary labels is controlled in the
full box. Its scale is three times the radius used in the replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

open Thermal.Length.Arrival (average place place_eq)
open NonGaussian.Threshold (axial_antitone)

variable {ν : State} {α A C : ℝ} {s d : ℕ}

private theorem average_const {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (a : V) (T : Finset ι) (f : ι → V)
    {Z : ℝ} (hT : 0 < T.card) (h : ∀ x ∈ T, ∀ y ∈ T, four g a a (f x) (f y) 1 ≤ Z) :
    average g T f a a 1 ≤ Z := by
  have ht := sum_le_sum fun i hi => sum_le_sum (h i hi)
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at ht
  have h₀ : 0 < (T.card:ℝ) := Nat.cast_pos.mpr hT
  unfold average
  rw [inv_mul_le_iff₀ (pow_pos h₀ _),sq,mul_assoc]
  exact ht

private theorem three (h : Growth ν α C) (hA : 0 < A) (hs : 1 ≤ s) (d : ℕ) :
    A * axial ν (3*s) * (amplitude ν d / amplitude ν (3*s)) ≤
    (9*A*C) * axial ν s * (amplitude ν d / amplitude ν s) := by
  have h₁ := amplitude_pos h.free s
  have h₂ := amplitude_pos h.free (3*s)
  have h₃ := amplitude_pos h.free d
  have h₄ : s ≤ 3*s := by omega
  have ha := axial_pos h.free s
  have hh := mul_le_mul (axial_antitone h.free h₄) (dilation h hs h₄ le_rfl) h₁.le ha.le
  field_simp
  push_cast at hh
  linarith only [hh]

theorem averaged (h : Growth ν α C) :
    ∃ A : ℝ, 0 < A ∧ ∀ s d : ℕ, 1 ≤ s → 4096*s ≤ d →
      ∀ᶠ N : ℕ in atTop, average (graph d N) (box (3*s)) (sample N) none none 1 ≤
        A * axial ν s * (amplitude ν d / amplitude ν s) := by
  obtain ⟨A,hA,ht⟩ := Spread.uniform h
  have hc := h.constant_pos
  refine ⟨9*A*C,by positivity,fun s d hs hd => ?_⟩
  filter_upwards [eventually_ge_atTop (3*s),ht d (by omega)] with N hN hn
  have hm (x : Site) (hx : x ∈ box (3*s)) : (place N 0 x).val ∈ box (3*s) := by
    rw [place_eq (fun _ hu => Critical.Cut.box_subset hN
      (by rwa [zero_add])) _ hx,zero_add]
    exact hx
  have hb : 0 < (box (3*s)).card := card_pos.mpr ⟨0,by simp [Critical.mem_box_norm]⟩
  refine le_trans (average_const _ _ _ _ hb ?_) (three h hA hs d)
  intro x hx y hy
  exact hn (3*s) (by omega) (by omega) (place N 0 x) (place N 0 y) (hm x hx) (hm y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
