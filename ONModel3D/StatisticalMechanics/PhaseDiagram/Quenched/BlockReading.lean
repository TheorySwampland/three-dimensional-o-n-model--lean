module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Box

/-! Finite block readings for the comparison in continuity/quenched.md, lines 65–75.
The ordinary cube and its image under doubling have the same normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open StatMech.FrontierA
open Periodic (cube cube_card blockAverage)

variable {N : ℕ+} {W : Spin N → ℝ} {A : Finset Site}

def blockReading (A : Finset Site) (W : Spin N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ x ∈ A, W (σ x)

theorem continuous_blockReading (A : Finset Site) (hW : Continuous W) :
    Continuous (blockReading A W) :=
  continuous_const.mul (continuous_finsetSum A fun x _ => hW.comp (continuous_apply x))

theorem dependsOn_blockReading (A : Finset Site) (W : Spin N → ℝ) :
    DependsOn (blockReading A W) (A : Set Site) := by
  intro σ τ he
  exact congrArg ((A.card : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x hx => congrArg W (he x hx))

theorem blockReading_cube (a : ℕ) (W : Spin N → ℝ) (σ : SpinConfiguration N) :
    blockReading (cube a) W σ = boxMean a W σ := rfl

theorem blockReading_torusShift {T : Type} [AddCommGroup T] [DecidableEq T]
    (W : Spin N → ℝ) (π : Site →+ T) (hA : Set.InjOn π (A : Set Site))
    (x : T) (η : PeriodicConfig N T) :
    blockReading A W (extendPeriod π (torusShift x η)) =
      blockAverage (A.image π) (W ∘ η) x := by
  rw [blockReading, blockAverage, Finset.card_image_of_injOn hA, Finset.sum_image hA]
  rfl

def evenCube (a : ℕ) : Finset Site :=
  (cube a).image (fun x => (2 : ℕ) • x)

theorem evenCube_card_eq_cube (a : ℕ) : (evenCube a).card = (cube a).card :=
  Finset.card_image_of_injective _ (nsmul_right_injective (by decide : (2 : ℕ) ≠ 0))

theorem evenCube_card (a : ℕ) : (evenCube a).card = isingDyadicSide a ^ 3 :=
  (evenCube_card_eq_cube a).trans (cube_card a)

theorem blockReading_evenCube (a : ℕ) (W : Spin N → ℝ) (σ : SpinConfiguration N) :
    blockReading (evenCube a) W σ = ((cube a).card : ℝ)⁻¹ * ∑ x ∈ cube a, W (σ (x + x)) := by
  have hi : Function.Injective (fun x : Site => (2 : ℕ) • x) :=
    nsmul_right_injective (by decide)
  rw [blockReading, evenCube_card_eq_cube, evenCube, Finset.sum_image hi.injOn]
  simp only [two_nsmul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
