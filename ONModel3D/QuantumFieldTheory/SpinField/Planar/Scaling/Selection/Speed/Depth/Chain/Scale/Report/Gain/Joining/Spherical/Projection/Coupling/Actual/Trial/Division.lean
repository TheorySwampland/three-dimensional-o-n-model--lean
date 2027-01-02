module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Sharing

/-! A measurable disjoint division gives the same integral as its indicator
weights. This includes the original midpoint cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

variable {I : Type} [Fintype I]

structure Division (s : I → Set Atlas.Space) : Prop where
  measurable : ∀ i, MeasurableSet (s i)
  disjoint : Pairwise fun i j => Disjoint (s i) (s j)
  cover : ∀ x, ‖x‖ = 1 → ∃ i, x ∈ s i

def assignment (s : I → Set Atlas.Space) (i : I) :=
  (s i).indicator (fun _ => (1:ℝ))

variable {s : I → Set Atlas.Space} (h : Division s)

include h

theorem Division.sharing : Sharing (assignment s) where
  measurable i := measurable_const.indicator (h.measurable i)
  nonneg i x _ := by
    by_cases hx : x ∈ s i <;> simp [assignment,hx]
  total x hx := by
    obtain ⟨i,hi⟩ := h.cover x hx
    rw [Finset.sum_eq_single i]
    · simp [assignment,hi]
    · intro j _ hj
      have he : x ∉ s j := fun h' => Set.disjoint_left.mp (h.disjoint hj) h' hi
      simp [assignment,he]
    simp

omit [Fintype I] in
theorem Division.integral (i : I) (z : Atlas.Space) (f : Vector → ℝ) :
    (∫ y, assignment s i (Atlas.chart z y) * f y) = ∫ y in Atlas.chart z ⁻¹' s i, f y := by
  rw [← integral_indicator ((chart_continuous z).measurable (h.measurable i))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : Atlas.chart z y ∈ s i <;> simp [assignment,hy,Set.mem_preimage]

omit h in
theorem piece_division {n : ℕ} (hn : 0 < n) :
    Division (piece (n := n)) := by
  refine ⟨piece_measurable,fun _ _ h => piece_disjoint h,?_⟩
  intro x hx
  have hx' : x ∈ ⋃ i : Fin (Atlas.count n), piece i := by
    unfold piece
    rw [iUnion_disjointed]
    obtain ⟨p,hp⟩ := Atlas.cover hn hx
    refine Set.mem_iUnion.mpr ⟨(Atlas.number n).symm p,?_⟩
    rw [tile,(Atlas.number n).apply_symm_apply]
    exact hp
  exact Set.mem_iUnion.mp hx'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
