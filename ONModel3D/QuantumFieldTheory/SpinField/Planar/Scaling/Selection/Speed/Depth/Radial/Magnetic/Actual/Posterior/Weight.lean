module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Pulse.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Product

/-! The Gibbs coefficients on a single ray are the divided powers
of the injected energy, computed in the regular test space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior

open Finset Filter MeasureTheory Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular times finite_step)
open Cylinder (inject)
open Actual.Reverse (Test lift)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Chain.Scale.Report.Gain.Carrier
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m s k n : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open LocalTest (Density generator boltzmann jet multiply regular_one)
open MvPowerSeries

theorem monomial_ray (x : regular hk) (i : ℕ) :
    generator (fun d => term d (ray x)) ^ i =
      monomial (Finsupp.single () i) (multiply x ^ i) := by
  have hm : generator (fun d => term d (ray x)) =
      monomial (Finsupp.single () 1) (multiply x) :=
    Insertion.Variation.spoke_generator _ _
  induction i with
  | zero => rw [pow_zero,pow_zero,Finsupp.single_zero,monomial_zero_one]
  | succ i ih =>
    rw [pow_succ,ih,hm,monomial_mul_monomial,← Finsupp.single_add,pow_succ]

theorem ray_power (x : regular hk) (k : ℕ) :
    coeff (Finsupp.single () k) (jet (fun d => term d (ray x)) k) =
      (k.factorial:ℝ)⁻¹ • multiply x ^ k := by
  rw [jet,map_sum,sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self k))]
  · rw [LocalTest.coefficient_power,monomial_ray,coeff_monomial_same]
  intro i _ hi
  have hn : Finsupp.single () k ≠ Finsupp.single () i :=
    fun h => hi (by simpa using congrArg Finsupp.degree h.symm)
  rw [LocalTest.coefficient_power,monomial_ray,coeff_monomial_ne hn,smul_zero]

theorem power_times (hk : K.push q = q) (f : Test A n) (i : ℕ) :
    (multiply (inject hk n f) ^ i) (inject hk n 1) = inject hk n (f^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ i ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ']
    exact inject_mul hk _ _

def density (e : Estimates hk) (x : regular hk) : Density Unit e :=
  boltzmann e (fun d => term d (ray x)) (ray_zero x)

def divided (f : Test A n) (k : ℕ) : Test A n := fun x => f x ^ k / k.factorial

theorem entry (e : Estimates hk) (f : Test A n) (k : ℕ) :
    (density e (inject hk n f)).entry (Finsupp.single () k) = inject hk n (divided f k) := by
  change coeff _ (jet (fun d => term d (ray (inject hk n f))) (Finsupp.single () k).degree)
    ⟨_,regular_one e⟩ = _
  rw [Finsupp.degree_single,ray_power,LinearMap.smul_apply,← inject_one e n,power_times,
    ← map_smul]
  exact congrArg (inject hk n) (funext fun x => by
    simp only [divided,Pi.smul_apply,Pi.pow_apply,smul_eq_mul,div_eq_mul_inv,mul_comm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
