module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Bond
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Double

/-! The radial factor in the conditional angle gap of continuity/state.md,
lines 19–23 and continuity/resample.md, line 138. Exterior phases are
retained on every bond crossing the boundary of the update. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)
open Charge (joinSpin)
open Amplitude (alignedExterior circleLaw inside regenerate updateSample first_join second_join
  integral_circleLaw coupling length)

variable {N : ℕ+} {i j : Fin N} {D : Finset Site} {U : Record i j}

theorem join_of_exteriorAngle (hij : i ≠ j) (τ : SpinConfiguration N) (hp : pr i j τ = U)
    (x : Site) : τ x = joinSpin hij (U x, XY.point (Length.exteriorAngle i j τ x)) := by
  rw [← hp]
  exact (Length.join_exteriorAngle hij τ x).symm

theorem updateSample_eq_join (hij : i ≠ j) (τ : SpinConfiguration N) (θ : SpinConfiguration 2)
    (hout : ∀ x ∉ D, τ x = joinSpin hij (U x, XY.point (θ x))) (z : ↥D → Circle) (x : Site) :
    updateSample hij τ (inside D U) z x =
      joinSpin hij (U x, XY.inside D x z * XY.outside D θ x) := by
  by_cases hx : x ∈ D
  · simp only [updateSample,fillRegion,dite_eq_left hx,XY.inside,XY.outside,ite_eq_left hx,mul_one]
    rfl
  · simp [updateSample,fillRegion,hx,XY.inside,XY.outside,hout x hx]

theorem pr_updateSample_of_exterior (hij : i ≠ j) (τ : SpinConfiguration N)
    (θ : SpinConfiguration 2) (hout : ∀ x ∉ D, τ x = joinSpin hij (U x, XY.point (θ x)))
    (z : ↥D → Circle) : pr i j (updateSample hij τ (inside D U) z) = U := by
  funext x
  rw [pr,updateSample_eq_join hij τ θ hout,Charge.spinProj_joinSpin]

theorem planeBond_updateSample_of_exterior (hij : i ≠ j) (τ : SpinConfiguration N)
    (θ : SpinConfiguration 2) (hout : ∀ x ∉ D, τ x = joinSpin hij (U x, XY.point (θ x)))
    (e : ↥(incidentBonds D)) (z : ↥D → Circle) :
    planeBond i j e.val (updateSample hij τ (inside D U) z) =
      radiusPair U e.val * XY.realTest (XY.bondCharge D e) (XY.bondPhase D θ e) z := by
  have hr : XY.realTest (XY.bondCharge D e) (XY.bondPhase D θ e) z =
      XY.re (XY.inside D e.val.1 z * XY.outside D θ e.val.1 /
        (XY.inside D (target e.val) z * XY.outside D θ (target e.val))) := by
    rw [mul_div_mul_comm]
    rfl
  rw [planeBond_apply,planePair,updateSample_eq_join hij τ θ hout,
    updateSample_eq_join hij τ θ hout,first_join,first_join,second_join,second_join,hr,XY.real_div]
  unfold radiusPair length XY.re XY.im
  ring

theorem planeBond_updateSample (hij : i ≠ j) (τ : SpinConfiguration N) (hp : pr i j τ = U)
    (e : ↥(incidentBonds D)) (z : ↥D → Circle) :
    planeBond i j e.val (updateSample hij τ (inside D U) z) =
      radiusPair U e.val * XY.realTest (XY.bondCharge D e)
        (XY.bondPhase D (Length.exteriorAngle i j τ) e) z :=
  planeBond_updateSample_of_exterior hij τ (Length.exteriorAngle i j τ)
    (fun x _ => join_of_exteriorAngle hij τ hp x) e z

theorem regenerate_planeBond_of_exterior (hij : i ≠ j) (β : ℝ) (H : C(Record i j,ℝ))
    (τ : SpinConfiguration N) (θ : SpinConfiguration 2)
    (hout : ∀ x ∉ D, τ x = joinSpin hij (U x, XY.point (θ x))) (e : ↥(incidentBonds D)) :
    regenerate hij β D U τ (weighted H (planeBond i j e.val)) =
      H U * (radiusPair U e.val * XY.angleAverage (XY.bondCharge D) (coupling β D (length U))
        (XY.bondPhase D θ) (XY.realTest (XY.bondCharge D e) (XY.bondPhase D θ e))) := by
  rw [regenerate,← integral_circleLaw,
    ← Length.integral_circleLaw_of_exterior hij β D U τ θ hout,← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [weighted_apply,pr_updateSample_of_exterior hij τ θ hout,
    planeBond_updateSample_of_exterior hij τ θ hout]

theorem regenerate_gap (hij : i ≠ j) (β : ℝ) (H : C(Record i j,ℝ))
    (τ : SpinConfiguration N) (hp : pr i j τ = U) (e : ↥(incidentBonds D)) :
    regenerate hij β D U (alignedExterior hij U) (weighted H (planeBond i j e.val)) -
      regenerate hij β D U τ (weighted H (planeBond i j e.val)) =
      H U * (radiusPair U e.val * XY.gap (XY.bondCharge D) (coupling β D (length U))
        (XY.bondPhase D (Length.exteriorAngle i j τ)) e) := by
  have ha (x : Site) (_ : x ∉ D) :
      alignedExterior hij U x = joinSpin hij (U x,XY.point (XY.aligned x)) := by
    simp only [alignedExterior,XY.aligned,XY.point_axis]
  rw [regenerate_planeBond_of_exterior hij β H _ XY.aligned ha e,
    regenerate_planeBond_of_exterior hij β H τ (Length.exteriorAngle i j τ)
      (fun x _ => join_of_exteriorAngle hij τ hp x) e,
    XY.aligned_bondPhase,XY.gap,mul_sub,mul_sub]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
