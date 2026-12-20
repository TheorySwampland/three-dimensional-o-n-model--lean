module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometryPlane
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallSplit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reflection through a coordinate plane of the centered free cube,
as in center-plane/normal.md, lines 3–9 and 95–108, and
center-plane/diamond.md, lines 3–10. The plane spins are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)
open scoped InnerProductSpace

variable {N : ℕ+}

theorem reflect_mem_box (k : Fin 3) (r : ℕ) (x : Site) :
    axisReflection k 0 x ∈ box r ↔ x ∈ box r := by
  rw [Pressure.box_mem_iff, Pressure.box_mem_iff]
  apply forall_congr'
  intro j
  by_cases hj : j = k
  · subst j
    simp only [axisReflection, Function.update_self]
    omega
  · simp only [axisReflection, Function.update_of_ne hj]

def boxMirror (k : Fin 3) (r : ℕ) : Critical.Mirror ↥(box r) :=
  (Wall.sitePlane k).finite (reflect_mem_box k r)

theorem boxMirror_flip (k : Fin 3) (r : ℕ) (x : ↥(box r)) :
    ((boxMirror k r).flip x).val = axisReflection k 0 x.val := rfl

theorem boxMirror_side (k : Fin 3) (r : ℕ) (x : ↥(box r)) :
    x ∈ (boxMirror k r).side ↔ 0 < x.val k := by
  change (0 : ℤ) < 2 * x.val k ↔ _
  omega

theorem boxMirror_closed (k : Fin 3) (r : ℕ) (x : ↥(box r)) :
    (boxMirror k r).flip x ∉ (boxMirror k r).side ↔ 0 ≤ x.val k := by
  rw [boxMirror_side, boxMirror_flip]
  simp [axisReflection]

private theorem same_half (k : Fin 3) (e : LatticeBond) : (Wall.sitePlane k).same e := by
  change (Wall.halfMirror (Normal.axis k) 0 (Normal.axis_mirror k 0)).SameHalf e.1 (target e)
  rw [Wall.halfMirror_sameHalf]
  simp only [Normal.axis_ht, target, Pi.add_apply, Pi.single_apply]
  split <;> omega

private theorem energy_splits (k : Fin 3) (r : ℕ) (s : Spin N) :
    (boxMirror k r).Splits (Wall.energy s (box r)) := by
  classical
  have he : (incidentBonds (box r)).filter (Wall.sitePlane k).same = incidentBonds (box r) :=
    Finset.filter_eq_self.mpr fun e _ => same_half k e
  have h : (Wall.sitePlane k).inside s (box r) = Wall.energy s (box r) := by
    funext ω
    rw [Wall.Plane.inside, he]
    rfl
  rw [← h]
  exact (Wall.sitePlane k).splits_inside (reflect_mem_box k r) s

private def opposite (s : Spin N) : Spin N :=
  ⟨-s.val, mem_sphere_zero_iff_norm.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp s.property))⟩

/-- Opposite exterior spins cancel every crossing term, while both
copies retain each internal bond with its original orientation. -/
private theorem weight_energy (s : Spin N) (Λ : Finset Site) (β : ℝ) (σ : Pattern N Λ) :
    weight β Λ 0 σ =
      Real.exp (β / 2 * (Wall.energy s Λ σ + Wall.energy (opposite s) Λ σ)) := by
  let f := field Λ 0 σ
  let H := ∑ e ∈ incidentBonds Λ, ⟪f e.1, f (target e)⟫_ℝ
  have he : 2 * H = Wall.energy s Λ σ + Wall.energy (opposite s) Λ σ := by
    simp only [H, Wall.energy, Pressure.energy_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e h => ?_
    by_cases hx : e.1 ∈ Λ
    · by_cases hy : target e ∈ Λ
      · simp [f, field, bondValue_apply, Wall.fill, fillRegion, hx, hy, two_mul]
      · simp [f, field, bondValue_apply, Wall.fill, fillRegion, hx, hy, opposite]
    · have hy := (mem_incident.mp h).resolve_left hx
      simp [f, field, bondValue_apply, Wall.fill, fillRegion, hx, hy, opposite]
  change Real.exp (β * H) = _
  rw [← he]
  congr 1
  ring

theorem weight_reflect (k : Fin 3) (r : ℕ) (β : ℝ) (σ : Pattern N (box r)) :
    weight β (box r) 0 (σ ∘ (boxMirror k r).flip) = weight β (box r) 0 σ := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  simp only [weight_energy s]
  exact congrArg (fun y => Real.exp (β / 2 * y)) (congrArg₂ (· + ·)
    ((Wall.sitePlane k).energy_flip (reflect_mem_box k r) s σ)
    ((Wall.sitePlane k).energy_flip (reflect_mem_box k r) (opposite s) σ))

theorem weight_stitch (k : Fin 3) (r : ℕ) (β : ℝ) (σ : Pattern N (box r)) :
    ∃ G : (↥(boxMirror k r).side → Spin N) → ℝ, ∀ η ζ,
      weight β (box r) 0 ((boxMirror k r).stitch σ η ζ) = G η * G ζ := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let H (ω : Pattern N (box r)) := Wall.energy s (box r) ω + Wall.energy (opposite s) (box r) ω
  refine ⟨fun η => Real.exp (β / 4 * H ((boxMirror k r).stitch σ η η)), fun η ζ => ?_⟩
  rw [weight_energy s, ← Real.exp_add]
  apply congrArg Real.exp
  unfold H
  linear_combination β / 4 * energy_splits k r s σ η ζ +
    β / 4 * energy_splits k r (opposite s) σ η ζ

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
