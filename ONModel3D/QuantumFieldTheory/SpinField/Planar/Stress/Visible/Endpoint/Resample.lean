module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize
public import ONModel3D.StatisticalMechanics.GibbsLimit
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# Resampling separated spins

A spin can be replaced by its Gibbs average in a small surrounding
cube. The averaged spin depends only on the closed cube, so the
replacement can be iterated for disjoint cubes in any order.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose (arm arm_translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r m : ℕ}
    {x : Fin m → Site} {Y : Observable} {S : Set Site}

/-- The radius includes the one lattice layer not resampled. -/
def hole (r : ℕ) (u : Site) := move u (box (r - 1))

theorem hole_subset (r : ℕ) (u : Site) : hole r u ⊆ move u (box r) :=
  Finset.map_subset_map.mpr (Cut.box_subset (Nat.sub_le _ _))

theorem hole_neighborhood (hr : 0 < r) (u : Site) :
    neighborhood (hole r u) ⊆ move u (box r) := by
  refine (XY.Current.Packing.neighborhood_move_subset u _).trans ?_
  apply Finset.map_subset_map.mpr
  simpa only [Nat.sub_add_cancel hr] using Activation.neighborhood_box (r - 1)

def face (r : ℕ) (u : Site) (i : Fin 2) : Observable :=
  gibbsAverage (hole r u) (fun σ => (σ u).val i)

theorem face_continuous (r : ℕ) (u : Site) (i : Fin 2) : Continuous (face r u i) :=
  Shell.continuous_gibbsAverage (coordinate_bounded u i)
    (fun _ _ h => by rw [h _ (Shell.Arm.center _ _)])

theorem face_depends (hr : 0 < r) (u : Site) (i : Fin 2) :
    DependsOn (face r u i) (move u (box r) : Set Site) := by
  have hd : DependsOn (fun σ : SpinConfiguration 2 => (σ u).val i) (hole r u : Set Site) :=
    fun _ _ h => congrArg (fun z : Spin 2 => z.val i) (h _ (Shell.Arm.center _ _))
  exact (gibbsAverage_dependsOn (coordinate_bounded u i).1 hd (hole r u)).mono
    (Finset.coe_subset.mpr (Finset.sdiff_subset.trans
      (Finset.union_subset (hole_subset r u) (hole_neighborhood hr u))))

theorem face_bound (r : ℕ) (u : Site) (i : Fin 2) (σ : SpinConfiguration 2) :
    |face r u i σ| ≤ arm betaChi (box (r-1)) 0 := by
  simpa only [face, hole, arm_translate] using
    Shell.Arm.single (Shell.Arm.center u (r-1)) i σ

private theorem product_update (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hd : Pairwise fun i j => Disjoint (move (x i) (box r)) (move (x j) (box r)))
    (l : Fin m → Fin 2) (I : Finset (Fin m)) (hY : IsBoundedObservable Y)
    (he : ∀ i ∈ I, ∀ σ η, Y (fillRegion (hole r (x i)) σ η) = Y σ) :
    (∫ σ, (∏ i ∈ I, face r (x i) (l i) σ) * Y σ ∂ν.toMeasure) =
      ∫ σ, (∏ i ∈ I, (σ (x i)).val (l i)) * Y σ ∂ν.toMeasure := by
  induction I using Finset.induction_on generalizing Y with
  | empty => simp
  | @insert i I hi ih =>
    let H : Observable := fun σ => (∏ j ∈ I, face r (x j) (l j) σ) * Y σ
    have hH : IsBoundedObservable H := (IsBoundedObservable.of_continuous
      (continuous_finsetProd I (fun j _ => face_continuous r (x j) (l j)))).mul hY
    have hfix (σ : SpinConfiguration 2) (η : Pattern 2 (hole r (x i))) :
        H (fillRegion (hole r (x i)) σ η) = H σ := by
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => ?_)
        (he i (Finset.mem_insert_self ..) σ η)
      apply face_depends hr
      intro u hu
      have hn : u ∉ hole r (x i) := fun h =>
        Finset.disjoint_left.mp (hd (show j ≠ i from fun h => hi (h ▸ hj))) hu
          (hole_subset _ _ h)
      exact dite_eq_right hn
    have hraw : IsBoundedObservable (fun σ => (σ (x i)).val (l i) * Y σ) :=
      (coordinate_bounded _ _).mul hY
    have hstep := ih hraw (by
      intro j hj σ η
      have hn : x i ∉ hole r (x j) := fun h =>
        Finset.disjoint_left.mp (hd (show i ≠ j from fun h => hi (h ▸ hj)))
          (Shell.Arm.center _ _) (hole_subset _ _ h)
      rw [he j (Finset.mem_insert_of_mem hj), fillRegion, dite_eq_right hn])
    simp only [Finset.prod_insert hi, mul_assoc]
    refine (integral_gibbsAverage_mul (free_isGibbs hν) (coordinate_bounded _ _) hH hfix).trans ?_
    change (∫ σ, (σ (x i)).val (l i) * ((∏ j ∈ I, face r (x j) (l j) σ) * Y σ)
      ∂ν.toMeasure) = _
    refine Eq.trans ?_ (hstep.trans ?_)
    · exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)
    · exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)

/-- An untouched exterior reading can be kept while resampling every
letter in the word. -/
theorem replace (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hd : Pairwise fun i j => Disjoint (move (x i) (box r)) (move (x j) (box r)))
    (hs : ∀ i, (move (x i) (box r) : Set Site) ⊆ S)
    (l : Fin m → Fin 2) (hY : IsBoundedObservable Y) (hy : DependsOn Y Sᶜ) :
    (∫ σ, (∏ i, face r (x i) (l i) σ) * Y σ ∂ν.toMeasure) =
      ∫ σ, (∏ i, (σ (x i)).val (l i)) * Y σ ∂ν.toMeasure := by
  refine product_update hν hr hd l _ hY fun i _ σ η => hy ?_
  intro u hu
  exact dite_eq_right (show u ∉ hole r (x i) from fun h => hu (hs i (hole_subset _ _ h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint
end
