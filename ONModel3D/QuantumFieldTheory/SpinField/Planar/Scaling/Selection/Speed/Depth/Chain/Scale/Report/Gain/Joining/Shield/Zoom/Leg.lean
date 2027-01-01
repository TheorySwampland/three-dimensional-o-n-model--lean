module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each magnetic point may have its own radius. The same constant pays for every leg for all sufficiently fine spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel Measured)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous)
open Stress (position)
open Network.Mobius.Table (Mesh dilate_unit)
open Critical.Interaction (UnitTwoPoint)
open scoped Topology Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {v : Point 2} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ}

open Stress.Fixed (IsBoundedObservable integral_gibbsAverage_mul coordinate_bounded)
open Stress.Fixed.Construction.Visible.Endpoint (hole hole_subset)

theorem point_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ},
      IsRawField S → p ≠ 0 → Measured ν S p → Q ∈ clusterLaws ν S p →
      UnitTwoPoint (normalizedKernel Q) Δ →
      ∀ {a : ℕ → Spacing}, Vanishing a →
      Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q) →
      ∀ r : Spacing, ∀ᶠ i in atTop, ∀ (u : Site) (d : Fin 2) σ,
        |r.val^Δ * (axialUnit hν (a i)).val * face (meshRadius (lens r (a i))) u d σ| ≤ K := by
  obtain ⟨K,hK,hk⟩ := axial_arm hν
  refine ⟨2*K,by positivity,?_⟩
  intro S p Q Δ hS hp hw hQ hU a ha hl r
  have hg := dilate_unit hν hS hp hw hQ hU ha hl r.property
  filter_upwards [hg.eventually_le_const one_lt_two,
    (lens_grows ha r).eventually_ge_atTop 5] with i hi hr u d σ
  let b := lens r (a i)
  have hb := (axialUnit hν b).property
  have hv := mul_pos (Real.rpow_pos_of_pos r.property Δ) (axialUnit hν (a i)).property
  rw [abs_mul,abs_of_pos hv]
  refine (mul_le_mul ((div_le_iff₀ hb).mp hi) (face_bound _ _ _ _)
    (abs_nonneg _) (mul_pos two_pos hb).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk b hr) two_pos.le

variable {r : Fin n → ℕ} {x : Fin n → Site} {V : Set Site}
    {Z : SpinConfiguration 2 → ℝ}

theorem word_update (hν : IsFreeBoundaryState betaChi ν) (hr : ∀ i, 0 < r i)
    (hd : Pairwise fun i j => Disjoint (move (x i) (box (r i))) (move (x j) (box (r j))))
    (d : Fin n → Fin 2) (I : Finset (Fin n)) (hZ : IsBoundedObservable Z)
    (he : ∀ i ∈ I, ∀ σ η, Z (fillRegion (hole (r i) (x i)) σ η) = Z σ) :
    (∫ σ, (∏ i ∈ I, face (r i) (x i) (d i) σ) * Z σ ∂ν.toMeasure) =
      ∫ σ, (∏ i ∈ I, (σ (x i)).val (d i)) * Z σ ∂ν.toMeasure := by
  induction I using Finset.induction_on generalizing Z with
  | empty => simp
  | @insert i I hi ih =>
    let H : SpinConfiguration 2 → ℝ := fun σ => (∏ j ∈ I, face (r j) (x j) (d j) σ) * Z σ
    have hb : IsBoundedObservable H := (IsBoundedObservable.of_continuous
      (continuous_finsetProd I (fun j _ => face_continuous (r j) (x j) (d j)))).mul hZ
    have hf (σ η) : H (fillRegion (hole (r i) (x i)) σ η) = H σ := by
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => ?_)
        (he i (Finset.mem_insert_self ..) σ η)
      apply face_depends (hr j)
      intro z hz
      exact dite_eq_right (show z ∉ hole (r i) (x i) from fun h =>
        Finset.disjoint_left.mp (hd (ne_of_mem_of_not_mem hj hi)) hz (hole_subset _ _ h))
    have hh := integral_gibbsAverage_mul (free_isGibbs hν) (coordinate_bounded (x i) (d i)) hb hf
    have hraw : IsBoundedObservable (fun σ => (σ (x i)).val (d i) * Z σ) :=
      (coordinate_bounded _ _).mul hZ
    have hu := ih hraw (by
      intro j hj σ η
      have hn : x i ∉ hole (r j) (x j) := fun h =>
        Finset.disjoint_left.mp (hd (ne_of_mem_of_not_mem hj hi)) (hole_subset _ _ h)
          (Stress.Fixed.Shell.Arm.center _ _)
      rw [he j (Finset.mem_insert_of_mem hj), fillRegion, dite_eq_right hn])
    simp only [Finset.prod_insert hi,mul_assoc]
    refine hh.trans ?_
    change (∫ σ, (σ (x i)).val (d i) * ((∏ j ∈ I, face (r j) (x j) (d j) σ) * Z σ)
      ∂ν.toMeasure) = _
    refine Eq.trans ?_ (hu.trans ?_)
    · exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)
    · exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
