module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Series
public import Mathlib.Probability.Moments.Covariance

/-! Single-copy XY observables for the temperature estimate and the
synchronous replica test. Only the latter allows an arbitrary constant
to be added to a nonnegative combination of cosines. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous

open MeasureTheory ProbabilityTheory PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open scoped InnerProductSpace

abbrev Reading := C(SpinConfiguration 2, ℝ)

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

def E : Reading →ₗ[ℝ] ℝ where
  toFun := readings ν
  map_add' X Y := integral_add
    (X.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (Y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  map_smul' c _ := integral_const_mul c _

theorem E_apply (X : Reading) : E ν X = ∫ σ, X σ ∂ν.toMeasure := rfl

theorem E_one : E ν 1 = 1 := by simp [E_apply]

def cov (X Y : Reading) : ℝ := E ν (X * Y) - E ν X * E ν Y

theorem cov_eq_covariance (X Y : Reading) :
    cov ν X Y = covariance X Y ν.toMeasure := by
  rw [covariance_eq_sub (X.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
    (Y.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))]
  rfl

def cosine (p : XY.Charge Site) : Reading := (Separation.character p).comp Separation.field

theorem cosine_apply (p : XY.Charge Site) (σ : SpinConfiguration 2) :
    cosine p σ = XY.re (p (XY.points Site σ)) := rfl

def dipole (p : Site × Site) : Reading := cosine (XY.evaluation p.1 / XY.evaluation p.2)

theorem dipole_apply (p : Site × Site) (σ : SpinConfiguration 2) :
    dipole p σ = ⟪(σ p.1).val,(σ p.2).val⟫_ℝ := (XY.inner_eq (σ p.1) (σ p.2)).symm

/-- Finite nonnegative combinations of cosines. -/
inductive IsTest : Reading → Prop
  | zero : IsTest 0
  | add {X Y} (hX : IsTest X) (hY : IsTest Y) : IsTest (X + Y)
  | smul {c : ℝ} {X} (hc : 0 ≤ c) (hX : IsTest X) : IsTest (c • X)
  | cosine (p : XY.Charge Site) : IsTest (cosine p)

theorem IsTest.dipole (p : Site × Site) : IsTest (dipole p) := .cosine _

theorem IsTest.sum {ι : Type*} (s : Finset ι) {X : ι → Reading}
    (h : ∀ i ∈ s, IsTest (X i)) : IsTest (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A constant shift does not affect a replica difference. -/
def Positive (X : Reading) : Prop := ∃ Y : Reading, IsTest Y ∧ ∃ c : ℝ, X = Y + c • (1 : Reading)

theorem IsTest.positive {X : Reading} (hX : IsTest X) : Positive X :=
  ⟨X,hX,0,by simp⟩

theorem IsTest.center {X : Reading} (hX : IsTest X) (c : ℝ) :
    Positive (X - c • (1 : Reading)) :=
  ⟨X,hX,-c,by rw [neg_smul,sub_eq_add_neg]⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous
end
