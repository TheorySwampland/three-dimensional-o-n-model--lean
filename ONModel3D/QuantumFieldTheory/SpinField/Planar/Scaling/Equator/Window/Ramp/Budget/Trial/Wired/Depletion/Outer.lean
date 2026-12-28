module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.First
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Split the contracted outer endpoint, apply the row inequality on
each patch, and contract it back in the physical row. All three
operations use the same depleted edge strengths. -/

public section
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

open Thermal.Exclusion.Wall.Response.Vector (outside)
open Thermal.Ring.Face (Index)
open Filter
open Thermal.Ring.Patch (τ tau_eq_fixed)
open NonGaussian.Bridge (response_nonneg)

theorem bound (hK : 0 < K) (hr : Rows K s N)
    (hs : 1 ≤ s) (hd : 40*s ≤ d) (ht : 1 ≤ t) (hu : 39*t ≤ d)
    (hv : d < 40*t) (hN : 41*t ≤ N) (hq : Ready s q) :
    let g := environment (identify G (oneRoot (outside d N))) q
    fixed g none S * Wire.weight betaChi s ≤
      (Fintype.card (Index 40):ℝ) * K * ∑ z ∈ box (3*s), response g 1 none (sample N z) := by
  intro g
  let B := outside d N
  let H := environment G (q ∘ oneRoot B)
  let P := piece N d t
  have h' : 4*s < d := by omega
  have hp := lift_ready hq h'
  have hw : 0 ≤ Wire.weight betaChi s := Real.sqrt_nonneg _
  have hm : fixed g none S = τ H B (Weak.left s N) := by
    rw [tau_eq_fixed]
    rfl
  rw [hm]
  refine (mul_le_mul_of_nonneg_right
    (shell ht hu hv.le (by omega : s < d) (q ∘ oneRoot B)) hw).trans ?_
  let Y := ∑ z ∈ box (3*s), response g 1 none (sample N z)
  have he (j : Index 40) (_ : j ∈ univ) :
      τ H (P j) (Weak.left s N) * Wire.weight betaChi s ≤ K * Y := by
    rw [tau_eq_fixed]
    have hi := hr (far hs hd hv hN j) hp
    dsimp only at hi
    rw [patch_graph (subset j)] at hi
    have hj := row_le (q := q) (s := s) (subset (N := N) (t := t) (d := d) j)
      (by omega) (by omega)
    rw [patch_graph (subset j)] at hj
    exact hi.trans (mul_le_mul_of_nonneg_left hj hK.le)
  rw [sum_mul]
  refine (sum_le_sum he).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem outer (ht : Current.BoundedTwist) :
    ∃ H : ℝ, 0 < H ∧ ∀ s d : ℕ, 1 ≤ s → 4096*s ≤ d → ∀ᶠ N : ℕ in Filter.atTop,
      ∀ q : Option ↥(box N) → ℝ, Ready s q →
      let g := environment (identify (freeGraph betaChi_pos.le (box N)) (oneRoot (outside d N))) q
      fixed g none (Finset.image some (Weak.left s N)) * Wire.weight betaChi s ≤
        H * ∑ z ∈ box (3*s), response g 1 none (sample N z) := by
  obtain ⟨K,hK,h⟩ := row_estimate ht
  have hp : 0 < Fintype.card (Index 40) := Fintype.card_pos
  refine ⟨(Fintype.card (Index 40):ℝ)*K,by positivity,?_⟩
  intro s d hs hd
  let t := d/39
  have ht' : 1 ≤ t := by unfold t; omega
  have hv : d < 40*t := by unfold t; omega
  have hu : 39*t ≤ d := by unfold t; omega
  filter_upwards [h s,eventually_ge_atTop (41*t)] with N hr hN
  exact fun q hq => bound hK hr hs (by omega) ht' hu hv hN hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
