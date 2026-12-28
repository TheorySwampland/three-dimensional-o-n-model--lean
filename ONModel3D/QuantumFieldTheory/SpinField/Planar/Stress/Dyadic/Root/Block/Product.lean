module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! Simultaneously remove the bonds of a separated family of cubes
and take the free thermodynamic limit. The cost is paid once per
cube and is uniform in the number of observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

open WallGate NonGaussian Filter

/-- Translate the free reference cube together with its support. -/
def law (z : Site) (r : ℕ) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw betaChi (move z (box (4 * r))) 0 (exterior 0)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : Site} {L : ℕ} {S : Finset Site}

theorem separate (c : Site) (L : ℕ)
    (hS : (S : Set Site).Pairwise (fun i j => 64 < ‖i - j‖)) :
    Pairwise fun i j : ↥S =>
      Disjoint (move (center c L i) (box (4 * (5 * width L))))
        (move (center c L j) (box (4 * (5 * width L)))) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun x hi hj => ?_
  have hd := dist_triangle_right (center c L i.val) (center c L j.val) x
  rw [center_dist,dist_comm _ x,dist_comm (center c L j.val) x,dist_eq_norm,dist_eq_norm] at hd
  have hx := (mem_move_box ..).mp hi
  have hy := (mem_move_box ..).mp hj
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hx hy
  have hw : 0 < (width L : ℝ) := Nat.cast_pos.mpr (width_pos L)
  have hs := mul_lt_mul_of_pos_left (hS i.property j.property (fun h => hij (Subtype.ext h))) hw
  linarith only [hd,hx,hy,hw,hs]

theorem family (c : Site) (L : ℕ)
    (hS : (S : Set Site).Pairwise (fun i j => 64 < ‖i - j‖)) :
    let r := 5 * width L
    ∀ᶠ m in atTop, Family (box m)
      (fun i : ↥S => move (center c L i) (box (4 * r)))
      (fun i : ↥S => move (center c L i) (box r))
      (fun i : ↥S => move (center c L i) (cubeWall (4 * r))) := by
  let r := 5 * width L
  have hr : 0 < r := Nat.mul_pos (by decide) (width_pos L)
  have hs : ∀ᶠ m in atTop, ∀ i : ↥S, move (center c L i) (box (4 * r)) ⊆ box m :=
    eventually_all.mpr fun _ => eventually_subset_box _
  filter_upwards [hs] with m hm
  exact ⟨hm, separate c L hS,
    fun _ => Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega)),
    fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
    fun _ => (Finset.disjoint_map _).mpr (cube_disjoint hr),
    fun _ => Finset.inter_subset_left.trans (moved_inside _ (by omega))⟩

private theorem core (hν : IsFreeBoundaryState betaChi ν) {C : ℝ}
    (hC : 0 < C) (hcost : ∀ r : ℕ, 2 ≤ r →
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (L : ℕ) (c : Site) (S : Finset Site)
    (hS : (S : Set Site).Pairwise (fun i j => 64 < ‖i - j‖))
    (f : Site → Observable) (hf : ∀ v ∈ S, IsBoundedObservable (f v))
    (hd : ∀ v ∈ S, DependsOn (f v) (move (center c L v) (box (5 * width L)) : Set Site)) :
    (∫ σ, ∏ i : ↥S, |f i σ| ∂ν.toMeasure) ≤
      (∏ _i : ↥S, C) * ∏ i : ↥S, ∫ σ, |f i σ| ∂(law (center c L i) (5 * width L)).toMeasure := by
  let r := 5 * width L
  have hr : 2 ≤ r := by have := width_pos L; unfold r; omega
  have hv := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  exact limit_estimate (K := ↥S) (Ω := box)
    (D := fun _ (i : ↥S) => move (center c L i) (box (4 * r)))
    (S := fun _ (i : ↥S) => move (center c L i) (box r))
    (T := fun _ (i : ↥S) => move (center c L i) (cubeWall (4 * r)))
    (ν := ν) NonGaussian.Threshold.betaChi_pos.le
    (fun m => ⟨0,origin_mem m⟩) (C := fun _ : ↥S => C) (fun _ => hC) hv
    (A := fun i : ↥S => (move (center c L i) (box r) : Set Site))
    (μ := fun i : ↥S => law (center c L i) r)
    (fun _ => tendsto_const_nhds) (family c L hS)
    (Eventually.of_forall fun _ _ => Set.inter_subset_left)
    (Eventually.of_forall fun _ i => (hcost r hr).move_by (center c L i))
    (F := fun i : ↥S => f i) (fun i => hf _ i.property) (fun i => hd _ i.property)

theorem comparison (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (c : Site) (S : Finset Site),
      (S : Set Site).Pairwise (fun i j => 64 < ‖i - j‖) →
      ∀ f : Site → Observable, (∀ v ∈ S, IsBoundedObservable (f v)) →
      (∀ v ∈ S, DependsOn (f v) (move (center c L v) (box (5 * width L)) : Set Site)) →
      (∫ σ, ∏ v ∈ S, |f v σ| ∂ν.toMeasure) ≤
        ∏ v ∈ S, C * ∫ σ, |f v σ| ∂(law (center c L v) (5 * width L)).toMeasure := by
  obtain ⟨C,hC,hcost⟩ := cost_inner ht
  refine ⟨C,hC,?_⟩
  intro L c S hS f hf hd
  have hb := core hν hC hcost L c S hS f hf hd
  rw [← Finset.prod_mul_distrib] at hb
  simp only [← Finset.prod_coe_sort S]
  exact hb

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
