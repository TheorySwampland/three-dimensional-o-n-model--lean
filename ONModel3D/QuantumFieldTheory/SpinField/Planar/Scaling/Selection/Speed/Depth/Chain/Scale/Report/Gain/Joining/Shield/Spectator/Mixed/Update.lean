module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Uniform

/-! Replace only the genuinely separated sites by conditional means. All short-distance collisions remain inside the original spin product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel normalizedLaw Measured Growth)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous
  hole hole_subset)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable integral_gibbsAverage_mul coordinate_bounded)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ} {a b : Spacing} {u : Site} {d : Fin 2}

variable {r : Fin n → ℕ} {x : Fin n → Site} {V : Set Site}
    {Z : Ω → ℝ}

theorem shade_continuous (r : ℕ) (x : Site) (i : Fin 2) : Continuous (shade r x i) := by
  by_cases hr : 5 ≤ r
  · simpa only [show shade r x i = face r x i from funext fun _ => ite_eq_left hr] using
      face_continuous r x i
  simp only [show shade r x i = (fun σ => (σ x).val i) from funext fun _ => ite_eq_right hr]
  exact (EuclideanSpace.proj i).continuous.comp (continuous_apply x).subtypeVal

theorem update (hν : IsFreeBoundaryState betaChi ν)
    (hd : ∀ i j, i ≠ j → 5 ≤ r i →
      Disjoint (StatisticalMechanics.move (x i) (box (r i))) (StatisticalMechanics.move (x j) (box (r j))))
    (d : Fin n → Fin 2) (I : Finset (Fin n)) (hZ : IsBoundedObservable Z)
    (he : ∀ i ∈ I, 5 ≤ r i → ∀ σ η, Z (fillRegion (hole (r i) (x i)) σ η) = Z σ) :
    (∫ σ, (∏ i ∈ I, shade (r i) (x i) (d i) σ) * Z σ ∂ν.toMeasure) =
      ∫ σ, (∏ i ∈ I, (σ (x i)).val (d i)) * Z σ ∂ν.toMeasure := by
  induction I using Finset.induction_on generalizing Z with
  | empty => simp
  | @insert i I hi ih =>
    let H : Ω → ℝ := fun σ => (∏ j ∈ I, shade (r j) (x j) (d j) σ) * Z σ
    have hb : IsBoundedObservable H := (IsBoundedObservable.of_continuous
      (continuous_finsetProd I (fun j _ => shade_continuous (r j) (x j) (d j)))).mul hZ
    have hh : (∫ σ, shade (r i) (x i) (d i) σ * H σ ∂ν.toMeasure) =
        ∫ σ, (σ (x i)).val (d i) * H σ ∂ν.toMeasure := by
      by_cases hr : 5 ≤ r i
      · simp only [shade,ite_eq_left hr]
        refine integral_gibbsAverage_mul (free_isGibbs hν) (coordinate_bounded (x i) (d i)) hb ?_
        intro σ η
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => ?_)
          (he i (Finset.mem_insert_self ..) hr σ η)
        have hz (z) (h : z ∈ StatisticalMechanics.move (x j) (box (r j))) : z ∉ hole (r i) (x i) :=
          fun h' => Finset.disjoint_left.mp (hd _ _ (ne_of_mem_of_not_mem hj hi).symm hr)
            (hole_subset _ _ h') h
        by_cases hj' : 5 ≤ r j
        · rw [shade,shade,ite_eq_left hj',ite_eq_left hj']
          apply face_depends (by omega)
          exact fun z h => dite_eq_right (hz z h)
        rw [shade,shade,ite_eq_right hj',ite_eq_right hj',fillRegion,
          dite_eq_right (hz _ (Stress.Fixed.Shell.Arm.center _ _))]
      simp only [shade,ite_eq_right hr]
    have hraw : IsBoundedObservable (fun σ => (σ (x i)).val (d i) * Z σ) :=
      (coordinate_bounded _ _).mul hZ
    have hu := ih hraw (by
      intro j hj hr σ η
      have hn : x i ∉ hole (r j) (x j) := fun h =>
        Finset.disjoint_left.mp (hd _ _ (ne_of_mem_of_not_mem hj hi) hr) (hole_subset _ _ h)
          (Stress.Fixed.Shell.Arm.center _ _)
      rw [he j (Finset.mem_insert_of_mem hj) hr, fillRegion, dite_eq_right hn])
    simp only [Finset.prod_insert hi,mul_assoc]
    refine hh.trans (Eq.trans ?_ (hu.trans ?_))
    · exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)
    · exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
