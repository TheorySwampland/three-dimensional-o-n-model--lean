module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueNetwork
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueVisitLocal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueVisitTrace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentBound

/-! The two signed dipole sectors bound the probability that a paired
orbit visits both marked sites. The finite connection is kept inside a
fixed region while the spin volumes grow. Only then is the region enlarged.
This yields the single-infinite-orbit exclusion at zero magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {β : ℝ} {R Λ : Finset Site}

theorem networkVolume_connectedIn_le (hβ : 0 ≤ β) (hR : R ⊆ Λ) {x y : Site}
    (hxy : x ≠ y) (hx : x ∈ Λ) (hy : y ∈ Λ) :
    (networkVolume hβ Λ).toMeasure.real {ω | ConnectedIn ω R x y} ≤
      2 * ((∫ σ, ⟪(σ x).val,(σ y).val⟫_ℝ ∂(plusLaw β Λ).toMeasure) *
        (∫ σ, ⟪(σ x).val,(σ y).val⟫_ℝ ∂(freeLaw β Λ).toMeasure)) := by
  let T := Λ \ {x,y}
  let i : ↥Λ := ⟨x,hx⟩
  let j : ↥Λ := ⟨y,hy⟩
  have hT : T ⊆ Λ := Finset.sdiff_subset
  have hij : i ≠ j := fun h => hxy (congrArg Subtype.val h)
  have hi : i.val ∉ T := by simp [T,i]
  have hj : j.val ∉ T := by simp [T,j]
  have hall (z : ↥Λ) (hzi : z ≠ i) (hzj : z ≠ j) : z.val ∈ T := by
    have hzx : z.val ≠ x := fun h => hzi (Subtype.ext h)
    have hzy : z.val ≠ y := fun h => hzj (Subtype.ext h)
    exact Finset.mem_sdiff.mpr ⟨z.property,by simp [hzx,hzy]⟩
  exact (networkVolume_le_connects hβ hR hT hij hi hj hall).trans
    (Segment.connects_le_dipole hβ hT hij hi hj hall)

private theorem tendsto_two_site (c : Colour) (hβ : 0 ≤ β) (x y : Site) :
    Tendsto (fun r => ∫ σ, ⟪(σ x).val,(σ y).val⟫_ℝ ∂(spinLaw c β (box r)).toMeasure)
      atTop (𝓝 (spinTwoPoint (spinState c β) (y-x))) := by
  rw [← integral_spin_inner_eq (state_stationary c hβ)]
  let F : C(SpinConfiguration 2,ℝ) := ⟨_,continuous_spin_inner 2 x y⟩
  exact ((continuous_readings_test F).tendsto _).comp (tendsto_spinLaw c hβ eventually_subset_box)

theorem networkLaw_connectedIn_le (hβ : 0 ≤ β) (R : Finset Site) (x y : Site) (hxy : x ≠ y) :
    (networkLaw hβ).toMeasure.real {ω | ConnectedIn ω R x y} ≤
      2 * spinTwoPoint (plusState β) (y-x) * spinTwoPoint (freeState β) (y-x) := by
  rw [mul_assoc]
  refine le_of_tendsto_of_tendsto (tendsto_networkVolume_connectedIn hβ R x y eventually_subset_box)
    (((tendsto_two_site .red hβ x y).mul (tendsto_two_site .blue hβ x y)).const_mul 2) ?_
  filter_upwards [eventually_subset_box R,eventually_subset_box {x},eventually_subset_box {y}]
    with r hr hx hy
  exact networkVolume_connectedIn_le hβ hr hxy (hx (Finset.mem_singleton_self x))
    (hy (Finset.mem_singleton_self y))

theorem networkLaw_connected_le (hβ : 0 ≤ β) (x y : Site) (hxy : x ≠ y) :
    (networkLaw hβ).toMeasure.real {ω | Connected ω x y} ≤
      2 * spinTwoPoint (plusState β) (y-x) * spinTwoPoint (freeState β) (y-x) :=
  le_of_tendsto (tendsto_networkLaw_connectedIn hβ hxy)
    (Eventually.of_forall fun R => networkLaw_connectedIn_le hβ R x y hxy)

theorem no_single_infinite_of_liminf (hβ : 0 ≤ β)
    (hg : liminf (fun r => pairAverage (spinTwoPoint (freeState β)) (box r)) atTop = 0) :
    (networkLaw hβ).toMeasure {ω | SingleInfinite ω} = 0 :=
  networkLaw_singleInfinite_null_of_liminf hβ (networkLaw_connected_le hβ) hg

theorem no_single_infinite_of_zero (hβ : 0 ≤ β) (hm : spontaneousMagnetization 2 β = 0) :
    (networkLaw hβ).toMeasure {ω | SingleInfinite ω} = 0 :=
  networkLaw_singleInfinite_null hβ hm (networkLaw_connected_le hβ)

theorem ae_no_single_infinite_of_zero (hβ : 0 ≤ β) (hm : spontaneousMagnetization 2 β = 0) :
    ∀ᵐ ω ∂(networkLaw hβ).toMeasure, ¬SingleInfinite ω := by
  rw [ae_iff]
  simpa only [not_not] using no_single_infinite_of_zero hβ hm

theorem ae_multiple_of_infinite (hβ : 0 ≤ β) (hm : spontaneousMagnetization 2 β = 0) :
    ∀ᵐ ω ∂(networkLaw hβ).toMeasure, ∀ p, InfiniteOrbit ω p → MultipleInfinite ω :=
  networkLaw_ae_multiple_of_infinite hβ hm (networkLaw_connected_le hβ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
