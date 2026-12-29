module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded part of a planar record gives almost the same prediction
of every bounded observable supported on the prescribed lattice scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Remote

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Displacement
open Scaling.Equator.Arm.Opening.Guard (Flat mem_cube)
open Scaling.Equator.Prior.Square (coordinate_norm)

def cut (D : Set ℂ) (m : ℕ) : Set ℂ := D ∩ Metric.closedBall 0 (m:ℝ)

theorem cut_bounded (D : Set ℂ) (m : ℕ) : Bornology.IsBounded (cut D m) :=
  Metric.isBounded_closedBall.subset Set.inter_subset_right

theorem cut_mono (D : Set ℂ) : Monotone (cut D) :=
  fun _ _ h => Set.inter_subset_inter_right D (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h))

theorem sites_cut_subset (a : Spacing) (D : Set ℂ) (m : ℕ) :
    Grid.sites a (cut D m) ⊆ Grid.sites a D := by
  intro x hx
  obtain ⟨hx,hm⟩ := Grid.mem_sites.mp hx
  exact Grid.mem_sites.mpr ⟨hx,hm.1⟩

private theorem norm_position_le (a : ℕ → Spacing) (i M : ℕ) {x : Site}
    (hx : x ∈ move 0 (box (M * Hole.Reduce.radius a i))) :
    ‖Grid.position (a i) x‖ ≤ ↑(2*M : ℕ) := by
  have hx' : ‖x‖ ≤ (M:ℝ)*Hole.Reduce.radius a i := by
    simpa only [sub_zero,Nat.cast_mul] using mem_cube.mp hx
  have ha : (a i).val * (Hole.Reduce.radius a i : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (inv_nonneg.mpr (a i).property.le))
      (a i).property.le
    rwa [mul_inv_cancel₀ (a i).property.ne'] at h
  have hcoord (j : Fin 3) : |location (a i) x j| ≤ (M:ℝ) := by
    change |(a i).val * (x j : ℝ)| ≤ _
    rw [abs_mul,abs_of_pos (a i).property]
    calc
      _ ≤ (a i).val*((M:ℝ)*Hole.Reduce.radius a i) :=
        mul_le_mul_of_nonneg_left ((coordinate_norm x j).trans hx') (a i).property.le
      _ = (M:ℝ)*((a i).val*(Hole.Reduce.radius a i : ℝ)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) ha
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |location (a i) x 1| + |location (a i) x 2| ≤ _
  push_cast
  linarith only [hcoord 1,hcoord 2]

theorem gap {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a) (D : Set ℂ)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ i in atTop, ∀ K : Finset Site, K ⊆ box (N * Hole.Reduce.radius a i) →
      ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
      (∫ σ, (ν.toMeasure[F | Cell.information (Grid.sites (a i) D)] σ -
        ν.toMeasure[F | Cell.information (Grid.sites (a i) (cut D m))] σ)^2 ∂ν.toMeasure) ≤ ε := by
  obtain ⟨M,_,hpred⟩ := Plane.Remote.eventually_prediction hν hN hε
  refine ⟨2*M,?_⟩
  filter_upwards [(Hole.Reduce.radius_tendsto ha).eventually hpred] with i hi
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Remote
end
