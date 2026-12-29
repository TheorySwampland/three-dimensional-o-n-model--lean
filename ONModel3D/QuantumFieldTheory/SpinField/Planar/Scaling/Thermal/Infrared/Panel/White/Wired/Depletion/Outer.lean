module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Depletion.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Face.Cover
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Depletion.Trial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Face.Cover

/-! Shrink the exterior to the covered belt by removing only loops
of the contracted graph. Subadditivity then splits the first harmonic
over a fixed number of patches, retaining the actual couplings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Depletion

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open Thermal.Ring.Face (Index)
open Thermal.Ring.Patch (τ split_one)
open Thermal.Length.Weak (left mem_left)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Exclusion.Wall.Response.Vector.Face (shrink)
open NonGaussian.Bridge (freeGraph)
open Thermal.Length (in_band Band)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired (mode_one mode_swap)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion (Ready lifted lift_one lift_ready piece covered band_sub band subset many far)
open NonGaussian.Bridge.Chain.Signed (environment)
open Critical

variable {β : Length.Band}
variable {s d N t : ℕ}

theorem shell (ht : 1 ≤ t) (hd : 39*t ≤ d) (hu : d ≤ 40*t) (hs : s < d)
    (q : ↥(box N) → ℝ) :
    let g := environment (ambient β N) q
    τ g (outside d N) (left s N) ≤ ∑ j : Index 40, τ g (piece N d t j) (left s N) := by
  intro g
  have he : Disjoint (left s N) (outside d N) :=
    disjoint_left.mpr fun x hx ho => outside_iff.mp ho
      (Cut.box_subset (by omega : s ≤ d-1) (mem_left.mp hx))
  have h₁ : Disjoint (left s N) (band N d t) := he.mono_right band_sub
  have h₂ : τ g (outside d N) (left s N) ≤ τ g (band N d t) (left s N) := by
    refine shrink g band_sub ?_ ?_
    · intro e hm hn
      have hy := not_not.mp (mt outside_iff.mpr hn)
      have hx := (Pressure.step_mem_box_succ hy e.val.2).2
      change target e.val - Pi.single e.val.2 1 ∈ box (d-1+1) at hx
      rw [target,add_sub_cancel_right,show d-1+1 = d by omega] at hx
      exact covered ht hd hu _ hm hx
    intro e hm hn
    have hy := not_not.mp (mt outside_iff.mpr hn)
    have hx := (Pressure.step_mem_box_succ hy e.val.2).1
    rw [show d-1+1 = d by omega] at hx
    exact covered ht hd hu _ hm hx
  rw [← mode_one g (band N d t),mode_swap g h₁.symm,mode_one] at h₂
  refine h₂.trans ((split_one g (left s N) (band N d t) (piece N d t)
    (fun i _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩) ?_).trans ?_)
  · intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact ⟨j,hj⟩
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [← mode_one,mode_swap g (he.mono_right (subset i)),mode_one]


open NonGaussian.Bridge (response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length Thermal.Length.Weak
open Thermal.Length.Arrival (place place_eq)
open Critical

variable {s d N r t l : ℕ} {c z : Site} {A : Finset ↥(box N)} {K H M : ℝ}
local notation "G" => ambient β N
local notation "G₁" => identify G (oneRoot A)
local notation "S" => Finset.image some (Weak.left s N)

open NonGaussian.Bridge.Chain.Signed (environment environment_jump)
variable {q : Option ↥(box N) → ℝ}
local notation "D₁" => environment G₁ q

open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Length.Weak.Exterior (edges)
open NonGaussian.Bridge (response_one)

variable {B : Finset ↥(box N)}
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
      none (Weak.sample N z)) ≤
    ∑ z ∈ box (3*s), response (environment (identify G (oneRoot (outside d N))) q) 1
      none (Weak.sample N z) := by
  refine sum_le_sum fun z hz => response_le (β := β) ha (x := place N 0 z) ?_
  intro h
  apply outside_iff.mp h
  rw [place_eq (fun _ hu => Cut.box_subset (by omega : 3*s ≤ N) (by rwa [zero_add])) _ hz,
    zero_add]
  exact Cut.box_subset (by omega : 3*s ≤ d-1) hz


open Filter
open Thermal.Ring.Patch (τ tau_eq_fixed)
open NonGaussian.Bridge (response_nonneg)

theorem bound (hK : 0 < K) (hr : Rows β K s N)
    (hs : 1 ≤ s) (hd : 40*s ≤ d) (ht : 1 ≤ t) (hu : 39*t ≤ d)
    (hv : d < 40*t) (hN : 41*t ≤ N) (hq : Ready s q) :
    let g := environment (identify G (oneRoot (outside d N))) q
    fixed g none S * Wire.weight β s ≤
      (Fintype.card (Index 40):ℝ) * K * ∑ z ∈ box (3*s), response g 1 none (Weak.sample N z) := by
  intro g
  unfold Rows at hr
  let B := outside d N
  let H := environment G (q ∘ oneRoot B)
  let P := piece N d t
  have h' : 4*s < d := by omega
  have hp := lift_ready hq h'
  have hw : 0 ≤ Wire.weight β s := Real.sqrt_nonneg _
  have hm : fixed g none S = τ H B (Weak.left s N) := by
    rw [tau_eq_fixed]
    rfl
  rw [hm]
  refine (mul_le_mul_of_nonneg_right
    (shell (β := β) ht hu hv.le (by omega : s < d) (q ∘ oneRoot B)) hw).trans ?_
  let Y := ∑ z ∈ box (3*s), response g 1 none (Weak.sample N z)
  have he (j : Index 40) (_ : j ∈ univ) :
      τ H (P j) (Weak.left s N) * Wire.weight β s ≤ K * Y := by
    rw [tau_eq_fixed]
    have hi := hr (far hs hd hv hN j) hp
    dsimp only at hi
    rw [patch_graph (β := β) (subset j)] at hi
    have hj := row_le (β := β) (q := q) (s := s) (subset (N := N) (t := t) (d := d) j)
      (by omega) (by omega)
    rw [patch_graph (β := β) (subset j)] at hj
    exact hi.trans (mul_le_mul_of_nonneg_left hj hK.le)
  rw [sum_mul]
  refine (sum_le_sum he).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem outer (ht : Current.BoundedTwist) :
    ∃ H : ℝ, 0 < H ∧ ∀ (β : Length.Band) (s d : ℕ), 1 ≤ s → 4096*s ≤ d → ∀ᶠ N : ℕ in Filter.atTop,
      ∀ q : Option ↥(box N) → ℝ, Ready s q →
      let g := environment (identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot (outside d N))) q
      fixed g none (Finset.image some (Weak.left s N)) * Wire.weight β s ≤
        H * ∑ z ∈ box (3*s), response g 1 none (Weak.sample N z) := by
  obtain ⟨K,hK,h⟩ := row_estimate ht
  have hp : 0 < Fintype.card (Index 40) := Fintype.card_pos
  refine ⟨(Fintype.card (Index 40):ℝ)*K,by positivity,?_⟩
  intro β s d hs hd
  let t := d/39
  have ht' : 1 ≤ t := by unfold t; omega
  have hv : d < 40*t := by unfold t; omega
  have hu : 39*t ≤ d := by unfold t; omega
  filter_upwards [h β s,eventually_ge_atTop (41*t)] with N hr hN
  exact fun q hq => bound hK hr hs (by omega) ht' hu hv hN hq


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Depletion
end
