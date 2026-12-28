module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Embed
import Mathlib.Tactic.Positivity

/-! The dyadic hit bound on an arbitrary finite free graph.
The exterior radii may already have decreased, and either
endpoint may lie on the boundary of the finite graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open NonGaussian.Bridge (freeGraph pairResponse)
open Current.Twist.Row.Aperture
open Thermal.Length
open Thermal.Ring.Patch (inclusion)
open Record.Contact (around around_mem)

variable {Λ : Finset Site} {N i t : ℕ} {z : Site} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
local notation "G" => freeGraph betaChi_pos.le Λ

theorem clear (he : Λ ⊆ box N) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hr : around z t ⊆ Λ) (hf : ∀ x : ↥Λ, x.val ∈ around z t → q x = 1) :
    Linear.Clear (Function.extend (inclusion he) q 0) z t := by
  have hm := (Free.extend (inclusion he) q).bounds hq hu
  refine ⟨hm.1,hm.2,Time.room (hr.trans he),fun x hx => ?_⟩
  have hx' : x.val ∈ around z t := around_mem.mpr (Critical.mem_box_norm.mp hx)
  let y : ↥Λ := ⟨x.val,hr hx'⟩
  exact ((Free.extend (inclusion he) q).value y).trans (hf y hx')

theorem price (he : Λ ⊆ box N) (hq : 0 ≤ q) (hu : q ≤ 1) (a b : ↥Λ) (hr : around z t ⊆ Λ) :
    Time.pay N (Function.extend (inclusion he) q 0) z t (inclusion he a) (inclusion he b) / 2 =
      ∑ j : ↥(around z t), pairResponse G q a b (inclusion hr j) / 2 := by
  have hv := Free.extend (inclusion he) q
  have hn := (hv.bounds hq hu).1
  rw [Time.pay_eq (hr.trans he) hn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pair_map (embedded betaChi_pos.le he) hv]
  rfl

theorem hit (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ℕ) {Λ : Finset Site} (q : ↥Λ → ℝ) (z : Site),
      0 ≤ q → q ≤ 1 → ∀ h : around z (10*2^i) ⊆ Λ,
      (∀ x : ↥Λ, x.val ∈ around z (10*2^i) → q x = 1) →
      ∀ a b : ↥Λ, a.val ∉ around z (10*2^i) → b.val ∉ around z (10*2^i) →
      (Arrival.visit (freeGraph betaChi_pos.le Λ) q a b
        (fun x => x.val ∈ around z (2^i))).toReal * Mesh.unit ν (2^i) ≤
        K * ∑ j : ↥(around z (10*2^i)),
          pairResponse (freeGraph betaChi_pos.le Λ) q a b (inclusion h j) / 2 := by
  rw [free_unique hν free_at_chi]
  obtain ⟨K,hK,h⟩ := budget ht
  refine ⟨2*K,by positivity,?_⟩
  intro i Λ q z hq hu hr hf a b ha hb
  obtain ⟨N,hN,he⟩ := ((h i).and (eventually_subset_box Λ)).exists
  let Q := Function.extend (inclusion he) q 0
  have hc := clear he hq hu hr hf
  have hn := hN Q z hc (inclusion he a) (inclusion he b)
    (fun h => ha (around_mem.mpr (Critical.mem_box_norm.mp h)))
    (fun h => hb (around_mem.mpr (Critical.mem_box_norm.mp h)))
  have hv := (embedded betaChi_pos.le he).visit (Free.extend (inclusion he) q) a b
    (A := fun x => x.val ∈ around z (2^i)) (B := Arrival.cube z (2^i))
    (fun _ hx => Critical.mem_box_norm.mpr (around_mem.mp hx))
  have hs := ENNReal.toReal_mono (Arrival.visit_finite _ hc.nonneg) hv
  rw [Mesh.unit,Nat.cast_pow,Nat.cast_two,← price he hq hu a b hr]
  refine (mul_le_mul_of_nonneg_right hs (Time.clock_pos i).le).trans (hn.trans_eq ?_)
  unfold Q
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
