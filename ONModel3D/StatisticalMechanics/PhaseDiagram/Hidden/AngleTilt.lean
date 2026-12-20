module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.AngleGap

/-! Finite bond tilts at fixed projection, continuity/state.md, lines
19–23 and continuity/resample.md, line 138. The decrease on each bond
is multiplied by the two radii before taking the partition ratio. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)
open Charge (joinSpin)
open Amplitude (alignedExterior inside regenerate updateSample integral_circleLaw coupling length)

variable {N : ℕ+} {i j : Fin N} {D : Finset Site} {U : Record i j} {S : Finset LatticeBond}

theorem planeTilt_updateSample_of_exterior (hij : i ≠ j) (τ : SpinConfiguration N)
    (θ : SpinConfiguration 2) (hout : ∀ x ∉ D, τ x = joinSpin hij (U x,XY.point (θ x)))
    (hS : S ⊆ incidentBonds D) (d : LatticeBond → ℝ) (z : ↥D → Circle) :
    planeTilt i j S d (updateSample hij τ (inside D U) z) =
      Real.exp (XY.tiltExponent (XY.bondCharge D) (drop S d D U) (XY.bondPhase D θ) z) := by
  rw [planeTilt_apply,XY.tiltExponent_apply,
    ← XY.sum_cut_mul hS d (fun e => planeBond i j e (updateSample hij τ (inside D U) z))]
  refine congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun e _ => ?_)
  have hdrop : drop S d D U e = XY.cut S d D e * radiusPair U e.val := by
    simp only [drop,XY.cut,ite_mul,zero_mul]
  rw [planeBond_updateSample_of_exterior hij τ θ hout,hdrop,mul_assoc]
  rfl

private theorem ratio_eq_average {I E : Type} [Fintype I] [Fintype E] (q : E → XY.Charge I)
    (A d : E → ℝ) (v : E → Circle) :
    XY.partitionRatio q A d v =
      XY.angleAverage q A v (fun z => Real.exp (XY.tiltExponent q d v z)) := by
  rw [XY.partitionRatio,XY.angleAverage,XY.partition]
  refine congrArg (· / XY.partition q A v) (integral_congr_ae (ae_of_all _ fun z => ?_))
  dsimp only
  rw [XY.angleWeight_decrease,one_mul,mul_comm]

theorem regenerate_planeTilt_of_exterior (hij : i ≠ j) (β : ℝ) (H : C(Record i j,ℝ))
    (τ : SpinConfiguration N) (θ : SpinConfiguration 2)
    (hout : ∀ x ∉ D, τ x = joinSpin hij (U x,XY.point (θ x)))
    (hS : S ⊆ incidentBonds D) (d : LatticeBond → ℝ) :
    regenerate hij β D U τ (weighted H (planeTilt i j S d)) =
      H U * XY.partitionRatio (XY.bondCharge D) (coupling β D (length U))
        (drop S d D U) (XY.bondPhase D θ) := by
  rw [regenerate,← integral_circleLaw,ratio_eq_average,
    ← Length.integral_circleLaw_of_exterior hij β D U τ θ hout,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [weighted_apply,pr_updateSample_of_exterior hij τ θ hout,
    planeTilt_updateSample_of_exterior hij τ θ hout hS]

theorem regenerate_planeTilt (hij : i ≠ j) (β : ℝ) (H : C(Record i j,ℝ))
    (τ : SpinConfiguration N) (hp : pr i j τ = U) (hS : S ⊆ incidentBonds D)
    (d : LatticeBond → ℝ) :
    regenerate hij β D U τ (weighted H (planeTilt i j S d)) =
      H U * XY.partitionRatio (XY.bondCharge D) (coupling β D (length U))
        (drop S d D U) (XY.bondPhase D (Length.exteriorAngle i j τ)) :=
  regenerate_planeTilt_of_exterior hij β H τ (Length.exteriorAngle i j τ)
    (fun x _ => join_of_exteriorAngle hij τ hp x) hS d

theorem regenerate_planeTilt_aligned (hij : i ≠ j) (β : ℝ) (H : C(Record i j,ℝ))
    (U : Record i j) (hS : S ⊆ incidentBonds D) (d : LatticeBond → ℝ) :
    regenerate hij β D U (alignedExterior hij U) (weighted H (planeTilt i j S d)) =
      H U * XY.partitionRatio (XY.bondCharge D) (coupling β D (length U))
        (drop S d D U) 1 := by
  have ha (x : Site) (_ : x ∉ D) :
      alignedExterior hij U x = joinSpin hij (U x,XY.point (XY.aligned x)) := by
    simp only [alignedExterior,XY.aligned,XY.point_axis]
  rw [regenerate_planeTilt_of_exterior hij β H _ XY.aligned ha hS d,XY.aligned_bondPhase]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
