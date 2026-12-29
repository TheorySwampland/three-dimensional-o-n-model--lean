module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Pair
public import Mathlib.Topology.Instances.EReal.Lemmas
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! Calibrate an integer word with one fixed lattice dipole. This
reading uses no probe normalization, exponent or change of scale.
Extended limits of the real readings need no a priori boundedness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Config)
open scoped Topology

def basePair (R : ℕ) : Fin (1+1) → Site := ![0,Pi.single 0 (R:ℤ)]

def quotient (ν : State) (R : ℕ) {m : ℕ} (X : Fin (m+m) → Site) (k : ℕ) : EReal :=
  ((raw ν X k / (raw ν (basePair R) k / 2) ^ m : ℝ) : EReal)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {a : ℕ → Spacing} {m R : ℕ} {x : Config 2 (m+m)} {X : Fin (m+m) → Site}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

private def unitPair : Config 2 (1+1) := ![0,Pi.single 0 1]

private theorem base_lift : Lift R unitPair (basePair R) := by
  intro i j
  fin_cases i <;> simp [unitPair,basePair,Pi.single_apply,mul_ite]

private theorem unit_injective : Function.Injective unitPair := by
  apply Matrix.injective_pair_iff_ne.mpr
  intro h
  simpa using congrFun h 0

include hν hS hp

private theorem base_limit (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hu : 0 < line Q 1) (hR : 0 < R) :
    Tendsto (fun j => (axialUnit hν (a j)).val ^ 2 * raw ν (basePair R) (scale R (a j)) / 2)
      atTop (𝓝 1) := by
  have ht := (base_lift.read hν hS hp ha hl hu hR unit_injective).div_const 2
  have he : radius (unitPair 0 - unitPair 1) = 1 := by
    simp [radius,unitPair,Pi.single_apply]
  rw [entry_pair hν hS hp ⟨a,ha,hl⟩ hu unit_injective,he,inv_pow,Real.sq_sqrt hu.le,
    mul_assoc,inv_mul_cancel₀ hu.ne',mul_one,div_self two_ne_zero] at ht
  exact ht

theorem Lift.quotient_limit (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hR : 0 < R) (hx : Lift R x X) (hi : Function.Injective x) :
    Tendsto (quotient ν R X ∘ scale R ∘ a) atTop (𝓝 (entry Q x : EReal)) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp (show Q ∈ clusterLaws ν S p from ⟨a,ha,hl⟩)
  have ht := (hx.read hν hS hp ha hl hu hR hi).div
    ((base_limit hν hS hp ha hl hu hR).pow m) (by rw [one_pow]; exact one_ne_zero)
  rw [one_pow,div_one] at ht
  refine (EReal.tendsto_coe.mpr ht).congr fun j => ?_
  simp only [Function.comp_apply,Pi.div_apply,quotient]
  rw [mul_div_assoc _ (raw ν (basePair R) _) 2,mul_pow,← pow_mul,two_mul,
    mul_div_mul_left _ _ (pow_pos (axialUnit hν _).property _).ne']

theorem Lift.interval (hQ : Q ∈ clusterLaws ν S p) (hR : 0 < R)
    (hx : Lift R x X) (hi : Function.Injective x) :
    liminf (quotient ν R X) atTop ≤ (entry Q x : EReal) ∧
    (entry Q x : EReal) ≤ limsup (quotient ν R X) atTop := by
  obtain ⟨a,ha,hl⟩ := hQ
  have ht := hx.quotient_limit hν hS hp ha hl hR hi
  rw [liminf_eq,limsup_eq]
  exact ⟨sSup_le fun _ hc => ge_of_tendsto ht ((scale_limit hR ha).eventually hc),
    le_sInf fun _ hc => le_of_tendsto ht ((scale_limit hR ha).eventually hc)⟩

theorem Lift.converges (hQ : Q ∈ clusterLaws ν S p) (hh : (clusterLaws ν S p).Subsingleton)
    (hR : 0 < R) (hx : Lift R x X) (hi : Function.Injective x) :
    Tendsto (quotient ν R X) atTop (𝓝 (entry Q x : EReal)) := by
  let a (k : ℕ) := reciprocal (R*(k+1)) (Nat.mul_pos hR (Nat.succ_pos _))
  have ha : Vanishing a := vanishing_reciprocal
    (r := fun k => R*(k+1)) (fun _ _ h => Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ h) hR) _
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hl := (full_of_subsingleton hν hS hp hh hQ).1.comp (Ratio.tendsto_atBot_of_vanishing ha)
  refine (hx.quotient_limit hν hS hp ha hl hR hi).congr fun j => ?_
  simp only [Function.comp_apply,a,scale_reciprocal hR (Nat.succ_pos _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
end
