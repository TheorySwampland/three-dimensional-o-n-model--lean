module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Estimate
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Comparison
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift

/-! Common reference volumes for lattice differences. A fixed separation
allows every small wall and its fourfold enlargement to be placed before
the mesh tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step

open Synchronous PhaseDiagram Determinant
open QuantumFieldTheory.SpinField
open Critical (mem_box_norm)
open Critical.Activation (neighborhood_box)
open Planar.Stress.Fixed (IsBoundedObservable)
open Planar.Stress.Fixed.Construction.Displacement (add_mem origin_mem inBox_bounded differences)
open Planar.Scaling.Thermal
open Heated.Rigid.Truncate (high)
open Line (moveBy)

variable {x y z : Site} {β a C D : ℝ} {p k n d r R : ℕ} {T : Finset Site}
  {X : Reading} {ν : Direction.Law}

theorem wall_subset (hr : 1 ≤ r) (x : Site) : neighborhood (wall x r) ⊆ move x (box r) := by
  have he := neighborhood_box (r-1)
  rw [Nat.sub_add_cancel hr] at he
  exact (XY.Current.Packing.neighborhood_move_subset _ _).trans (Finset.map_subset_map.mpr he)

theorem wall_disjoint (hr : 1 ≤ r) (hs : ((8*r : ℕ):ℝ) < ‖x-z‖) :
    Disjoint (neighborhood (wall x r)) (neighborhood (wall z r)) := by
  refine Finset.disjoint_left.mpr fun t ht ht' => ?_
  have h₁ : t-x ∈ box r := (mem_move x _).mp (by simpa using wall_subset hr x ht)
  have h₂ : t-z ∈ box r := (mem_move z _).mp (by simpa using wall_subset hr z ht')
  have h := norm_sub_le (t-z) (t-x)
  rw [show t-z-(t-x) = x-z by abel] at h
  have hu := h.trans (add_le_add (mem_box_norm.mp h₂) (mem_box_norm.mp h₁))
  push_cast at hs
  linarith only [hs,hu,Nat.cast_nonneg (α := ℝ) r]

theorem room {B M : ℕ} (hx : x ∈ box (B*R)) (hr : r ≤ R) (hm : B+4 ≤ M) :
    move x (box (4*r)) ⊆ box (M*R) := by
  intro t ht
  have h : t - x ∈ box (4*r) := (mem_move x _).mp (by simpa using ht)
  have he : B*R + 4*r ≤ M*R := by
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hr) _).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hm
  simpa only [add_sub_cancel] using Critical.Cut.box_subset he (add_mem hx h)

/-- A common law for all positions in T, with the same small-wall price. -/
def Reference (β : ℝ) (T : Finset Site) (ν : Direction.Law) : Prop :=
  ν = XY.freeState β ∨ ∃ Λ, T ⊆ Λ ∧ ν = XY.freeLaw β Λ

theorem Reference.price (h : Reference β T ν) (hc : Moment.Control β n C) (hn : n ≤ r)
    (ht : move x (box (4*r)) ⊆ T) (hp : 1 ≤ p) (hX : DependsOn X (box r : Set Site)) :
    Direction.moment ν p (predict β (wall x r) (moveBy x X)) ≤ C * high β p X r := by
  rcases h with rfl | ⟨Λ,hΛ,rfl⟩
  · exact hc.predict_infinite x hn hp hX
  exact hc.predict_finite hn hp hX (ht.trans hΛ)

theorem Prepared.of_high (hν : Detect.Row β (XY.freeState β)) (h : Reference β T ν)
    (hc : Moment.Control β n C) (hn : n ≤ r) (ht : move x (box (4*r)) ⊆ T) (hp : 1 ≤ p)
    (hX : DependsOn X (box d : Set Site)) (hd : d+k < r)
    (hu : ∀ I : List (Fin 3), I.length ≤ k →
      high β (4*p) (differences I X) r ≤ D / (R:ℝ)^I.length) :
    Prepared β T ν p R r (C*D) x X k := by
  have hr := hc.start.trans hn
  have hi (I : List (Fin 3)) (hI : I.length ≤ k) :
      DependsOn (difference I X) (box (r-1) : Set Site) :=
    (Transfer.differences_local hν (inBox_bounded _ (.of_continuous X.continuous) hX)
      I (by omega : d+I.length ≤ r-1)).dependsOn
  constructor
  · intro I hI
    refine ⟨Planar.Stress.Fixed.shift_dependsOn (hi I hI) x, (wall_subset hr _).trans ?_⟩
    exact (Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega : r ≤ 4*r))).trans ht
  intro I hI
  refine (h.price hc hn ht (by omega : 1 ≤ 4*p)
    ((hi I hI).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))))).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hu I hI) (zero_le_one.trans hc.cost)

theorem spin_zero (a : ℝ) (k : Fin 2) : DependsOn (spin a k) (box 0 : Set Site) := by
  intro σ τ he
  simp only [spin,ContinuousMap.coe_mk,he 0 (origin_mem _)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step
end
