module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Dilation
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Reading
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Hold
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Coefficient

/-! One endpoint of a reversed field path and the powers of its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open Sector
open Transfer (Reading)

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

/-- The k-th unnormalized charge, without a factor of the endpoint radius. -/
def raw (x : V) (k : ℕ) : Reading V where
  toFun q := XY.coefficient R.graph.charge (R.graph.weaken (extend q))
    (XY.evaluation (some x) ^ k / XY.evaluation none ^ k)
  continuous_toFun := (continuous_coefficient _ _).comp continuous_extend

/-- The same charge with all the endpoint radii retained. -/
def sealed (x : V) (k : ℕ) : Reading V where
  toFun q := Degree.mass R.graph (some x) none k (extend q)
  continuous_toFun := (Degree.continuous_mass _ _ _ _).comp continuous_extend

/-- An additional open charge now located at y. -/
def moving (x : V) (k : ℕ) (y : V) : Reading V where
  toFun q := tagged R.graph (extend q)
    (Pi.single (some x) k + Pi.single (some y) 1) (Pi.single none (k+1))
  continuous_toFun := (continuous_tagged _ _ _).comp continuous_extend

omit [DecidableEq V] in
theorem raw_nonneg (x : V) (k : ℕ) (q : V → ℝ) : 0 ≤ R.raw x k q :=
  XY.coefficient_nonneg _ (R.graph.weaken_nonneg _) _

omit [DecidableEq V] in
theorem raw_mono (x : V) (k : ℕ) : Monotone (R.raw x k) := by
  intro q r h
  exact FixedCenter.Large.Lift.coefficient_mono _ (R.graph.weaken_nonneg _)
    (R.graph.weaken_mono (extend_mono h)) _

omit [DecidableEq V] in
theorem raw_eq (x : V) (k : ℕ) (q : V → ℝ) :
    R.raw x k q = R.Z q * (R.weaken q).moment x k := by
  have he (z : Option V → Circle) :
      (XY.evaluation (some x) ^ k / XY.evaluation none ^ k : XY.Charge (Option V)) z =
        (XY.evaluation x ^ k) (relative V z) := by
    change (XY.evaluation (some x) ^ k) z / (XY.evaluation none ^ k : XY.Charge (Option V)) z = _
    simp only [ContinuousMonoidHom.pow_apply]
    exact (div_pow _ _ _).symm
  rw [moment, ← R.fourier_relative q _ _ he, XY.fourier]
  exact (mul_div_cancel₀ _ (R.Z_pos q).ne').symm

theorem sealed_nonneg (x : V) (k : ℕ) (q : V → ℝ) : 0 ≤ R.sealed x k q :=
  Degree.mass_nonneg _ _ _ _ _

theorem moving_nonneg (x : V) (k : ℕ) (y : V) (q : V → ℝ) : 0 ≤ R.moving x k y q :=
  tagged_nonneg _ _ _ _

theorem sealed_eq (x : V) (k : ℕ) (q : V → ℝ) :
    R.sealed x k q = Real.sqrt (q x) ^ k * R.raw x k q := by
  have hp (y : Option V) : XY.Current.ratePower (Real.sqrt ∘ extend q) (Pi.single y k) =
      (Real.sqrt (extend q y)) ^ k := by
    rw [XY.Current.ratePower, Finset.prod_eq_single_of_mem y (Finset.mem_univ y),
      Pi.single_eq_same, Function.comp_apply]
    exact fun _ _ h => by rw [Pi.single_eq_of_ne h, pow_zero]
  simp only [sealed, ContinuousMap.coe_mk, Degree.mass, tagged, XY.Current.monomial_single,
    hp, extend_some, extend_none, Real.sqrt_one,
    one_pow, mul_one]
  rfl

theorem sealed_one (x : V) (k : ℕ) :
    R.sealed x k 1 = R.Z 1 * R.moment x k := by simp [sealed_eq, raw_eq]

theorem moving_self (x : V) (k : ℕ) : R.moving x k x = R.sealed x (k+1) := by
  ext q
  simp only [moving, sealed, ContinuousMap.coe_mk, Degree.mass, ← Pi.single_add]

theorem moving_ghost (x : V) (k : ℕ) {q : V → ℝ} (hq : 0 ≤ q) :
    tagged R.graph (extend q) (Pi.single (some x) k + Pi.single none 1)
      (Pi.single none (k+1)) = R.sealed x k q := by
  rw [Pi.single_add, Degree.cancel R.graph (extend_nonneg hq), extend_none, mul_one]
  rfl

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
