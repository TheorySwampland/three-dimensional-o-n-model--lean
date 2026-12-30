module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Remote.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Remote
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Remote

/-! The effect of remote sites on a local predictor. The physical
cutoff is fixed and the lattice radius varies with the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Remote

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Planar.Stress.Fixed.Gap.Report (Test)
open Equator.Arm.Opening.Guard (Flat mem_cube)
open Recovery Recovery.Plane
open Recovery.Plane.Footprint.Exterior
open Recovery.Plane.Footprint.Exterior.Remote (cut cut_bounded sites_cut_subset norm_position_le)

theorem radius_mass {a : ℕ → Spacing} {B : ℕ → Band}
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (B i)) atTop (𝓝 0)) :
    Tendsto (fun i => (Hole.Reduce.radius a i : ℝ) * Thermal.m (B i)) atTop (𝓝 0) := by
  have hm i := m_nonneg (Length.in_band (B i).property)
  refine squeeze_zero (fun i => mul_nonneg (Nat.cast_nonneg _) (hm i)) (fun i => ?_) hmass
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr (a i).property.le)) (hm i)

theorem gap {B : ℕ → Band} {a : ℕ → Spacing}
    (hc : Guard.Corner) (ha : Vanishing a)
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (B i)) atTop (𝓝 0))
    (D : Set ℂ)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ i in atTop, ∀ K : Finset Site, K ⊆ box (N * Hole.Reduce.radius a i) →
      ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
      (∫ σ, ((XY.freeState (B i)).toMeasure[F | Cell.information (Grid.sites (a i) D)] σ -
        (XY.freeState (B i)).toMeasure[F | Cell.information (Grid.sites (a i) (cut D m))] σ)^2 ∂(XY.freeState (B i)).toMeasure) ≤ ε := by
  obtain ⟨M,_,hpred⟩ := Opening.Remote.eventually_prediction hc
    (Hole.Reduce.radius_tendsto ha) (radius_mass hmass) hN hε
  refine ⟨2*M,?_⟩
  filter_upwards [hpred] with i hi
  intro K hK F hF hdep
  let J := (Grid.finite_sites (a i) (cut_bounded D (2*M))).toFinset
  let Q := Grid.sites (a i) D \ Grid.sites (a i) (cut D (2*M))
  have hJ : (J : Set Site) = Grid.sites (a i) (cut D (2*M)) := Set.Finite.coe_toFinset _
  have hflat : Flat J := by
    intro x hx
    have hread : x ∈ (J : Set Site) := hx
    rw [hJ] at hread
    exact (Grid.mem_sites.mp hread).1
  have hK' : K ⊆ move 0 (box (N * Hole.Reduce.radius a i)) := fun x hx =>
    mem_cube.mpr (by simpa only [sub_zero] using Critical.mem_box_norm.mp (hK hx))
  have hQ : Disjoint Q (move 0 (box (M * Hole.Reduce.radius a i)) : Set Site) := by
    refine Set.disjoint_left.mpr fun x hx hn => hx.2 (Grid.mem_sites.mpr ⟨
      (Grid.mem_sites.mp hx.1).1, (Grid.mem_sites.mp hx.1).2, ?_⟩)
    rw [Metric.mem_closedBall,dist_zero_right]
    exact norm_position_le a i M hn
  have hfull : (J : Set Site) ∪ Q = Grid.sites (a i) D := by
    rw [hJ]
    ext x
    constructor
    · exact fun h => h.elim (fun ht => sites_cut_subset (a i) D (2*M) ht) (fun hh => hh.1)
    · intro hx
      by_cases he : x ∈ Grid.sites (a i) (cut D (2*M))
      · exact Or.inl he
      · exact Or.inr ⟨hx,he⟩
  have h := hi 0 J K Q hflat hK' hQ F hF hdep
  rwa [hfull,hJ] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Remote
end
