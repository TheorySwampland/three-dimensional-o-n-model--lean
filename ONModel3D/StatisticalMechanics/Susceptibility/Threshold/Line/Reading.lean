module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Average
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Reading
public import ONModel3D.StatisticalMechanics.Translation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! The two real observables of the lattice argument are paired by
covariance under one translation-invariant law. The smooth tests are
translated before centering, and the far-side differences go backwards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open MeasureTheory Synchronous
open scoped InnerProductSpace

abbrev State := ProbabilityMeasure (SpinConfiguration 2)
abbrev Space (μ : State) := Lp ℝ 2 μ.toMeasure

def moveBy (a : Site) : Module.End ℝ Reading where
  toFun X := X.comp ⟨shift a,continuous_shift _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem moveBy_apply (a : Site) (X : Reading) (σ : SpinConfiguration 2) :
    moveBy a X σ = X (shift a σ) := rfl

theorem moveBy_zero (X : Reading) : moveBy 0 X = X := by
  ext σ
  rw [moveBy_apply,show shift (N := 2) 0 σ = σ by funext x; simp [shift]]

theorem moveBy_add (a b : Site) (X : Reading) :
    moveBy (a+b) X = moveBy a (moveBy b X) := by
  ext σ
  rw [moveBy_apply,moveBy_apply,moveBy_apply]
  congr 1
  funext x
  simp only [shift,add_assoc]

def translation (a : Site) : Step Reading := ⟨moveBy a,moveBy (-a)⟩

variable (μ : State)

def center (X : Reading) : Reading := X - E μ X • (1 : Reading)

def read (X : Reading) : Space μ := ContinuousMap.toLp 2 μ.toMeasure ℝ X

def centered : Reading →ₗ[ℝ] Space μ where
  toFun X := read μ (center μ X)
  map_add' X Y := by
    simp only [center,read,map_add,map_sub,add_smul]
    abel
  map_smul' a X := by simp [center,read,smul_sub,smul_smul]

theorem inner_read (X Y : Reading) : ⟪read μ X,read μ Y⟫_ℝ = E μ (X*Y) := by
  rw [read, read, ContinuousMap.inner_toLp, E_apply]
  simp only [ContinuousMap.mul_apply, starRingEnd_apply,star_trivial,mul_comm]

theorem cov_inner (X Y : Reading) : cov μ X Y = ⟪centered μ X,read μ Y⟫_ℝ := by
  change _ = ⟪read μ (center μ X),read μ Y⟫_ℝ
  rw [inner_read, center, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul]
  rfl

def pairing : Reading →ₗ[ℝ] Reading →ₗ[ℝ] ℝ where
  toFun X := {
    toFun := cov μ X
    map_add' Y Z := by simp only [cov,mul_add,map_add]; ring
    map_smul' a Y := by simp only [cov,mul_smul_comm,map_smul,smul_eq_mul,RingHom.id_apply]; ring }
  map_add' X Y := by
    ext Z
    change cov μ (X+Y) Z = cov μ X Z + cov μ Y Z
    simp only [cov,add_mul,map_add]
    ring
  map_smul' a X := by
    ext Z
    change cov μ (a • X) Z = a * cov μ X Z
    simp only [cov,smul_mul_assoc,map_smul,smul_eq_mul]
    ring

variable {μ}

theorem mean_move (h : IsTranslationInvariant μ) (a : Site) (X : Reading) :
    E μ (moveBy a X) = E μ X := by
  have he := integral_translate a μ X.continuous
  rw [(translationInvariant_iff μ).mp h a] at he
  exact he.symm

theorem cov_move (h : IsTranslationInvariant μ) (a : Site) (X Y : Reading) :
    cov μ (moveBy a X) (moveBy a Y) = cov μ X Y := by
  rw [cov,← show moveBy a (X*Y) = moveBy a X * moveBy a Y from rfl,
    mean_move h,mean_move h,mean_move h]
  rfl

theorem translation_linked (h : IsTranslationInvariant μ) (a : Site) :
    (translation a).linked (pairing μ) := by
  intro X Y
  have he := cov_move h a X (moveBy (-a) Y)
  rw [← moveBy_add,add_neg_cancel,moveBy_zero] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
end
