module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement.Scale

/-! Choose one pair of physical walls for an entire preparation filter.
The same arrays supply the pairing, both wall readings and the estimate
used by the single and double cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement

open Filter MeasureTheory StatisticalMechanics
open Thermal.Ring (inner)
open Single (depth)
open Stress.Fixed (prediction)
open Wall (Geometry nearScale farScale vacuum)
open scoped Topology

variable {B K n t r : ℕ} {d M : ℝ}
variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
  {X Z : ι → Wall.Observable} {x : ι → Site}

/-- Local arrays before any projection. -/
def pairing (X Z : ι → Wall.Observable) (x : ι → Site) (i : ι) :=
  ∫ σ, X i σ * Z i (shift (x i) σ) ∂vacuum

theorem realize [l.NeBot] (ht : Current.BoundedTwist) (hB : 8 < B) (hK : 256 ≤ K)
    (hu : Tendsto N l atTop) (hX : Local l N (scale B K) X) (hZ : Local l N 1 Z)
    (hx : ∀ᶠ i in l, 40 * (↑(4 * B * N i : ℕ) : ℝ) ≤ ‖x i‖) (d : ℝ) :
    ∃ P : ι → Wall.Pair,
      (∀ᶠ i in l, (P i).X = X i ∧ ∀ σ, (P i).Y σ = Z i (shift (x i) σ)) ∧
      (∀ᶠ i in l, Geometry (P i) B K (N i)) ∧
      (∃ C : ℝ, ∀ c > C, ∀ᶠ i in l, Cover (P i) B K (N i) d c) ∧
      (fun i => ∫ σ, (P i).source σ ∂vacuum) =ᶠ[l] pairing X Z x := by
  classical
  obtain ⟨M,h⟩ := at_pair hB hK hu hX hZ hx d
  obtain ⟨_,p₀,_⟩ := h.exists
  let R (i : ι) (p : Wall.Pair) := Geometry p B K (N i) ∧ p.X = X i ∧
    (∀ σ, p.Y σ = Z i (shift (x i) σ)) ∧ Source.Prepared p B K (N i) d M
  let P (i : ι) := if hi : ∃ p, R i p then hi.choose else p₀
  have hp : ∀ᶠ i in l, R i (P i) := by
    filter_upwards [h] with i hi
    unfold P
    rw [dite_eq_left (show ∃ p, R i p from hi)]
    exact hi.choose_spec
  have hg := hp.mono fun _ hu => hu.1
  refine ⟨P,hp.mono (fun _ hu => ⟨hu.2.1, hu.2.2.1⟩),hg,
    Source.cover_of_prepared ht hg ⟨M,hp.mono (fun _ hu => hu.2.2.2)⟩,?_⟩
  filter_upwards [hp] with i hi
  unfold pairing Wall.Pair.source
  simp_rw [hi.2.1,hi.2.2.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement
end
