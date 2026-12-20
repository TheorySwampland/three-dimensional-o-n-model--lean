module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Mean
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Positive log-concave site weights. Both a homogeneous field
and each partial window live on the same disc, so every intermediate
weight is admissible for the coordinate covariance estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {T ι : Type}

abbrev Weight (T : Type) (i j : Fin N) := T → Transverse i j → ℝ

theorem admissible_one (T : Type) (i j : Fin N) :
    IsChargeWeight i j (1 : Weight T i j) :=
  ⟨fun _ => continuousOn_const,fun _ _ _ => one_pos,
    fun _ => concaveOn_const (Real.log 1) (convex_closedBall _ _)⟩

theorem admissible_mul {f g : Weight T i j} (hf : IsChargeWeight i j f)
    (hg : IsChargeWeight i j g) : IsChargeWeight i j (f*g) := by
  refine ⟨fun t => (hf.continuousOn t).mul (hg.continuousOn t),
    fun t u hu => mul_pos (hf.positive t u hu) (hg.positive t u hu),fun t => ?_⟩
  exact ((hf.concave t).add (hg.concave t)).congr fun u hu =>
    (Real.log_mul (hf.positive t u hu).ne' (hg.positive t u hu).ne').symm

theorem admissible_prod (A : Finset ι) (f : ι → Weight T i j)
    (hf : ∀ x ∈ A, IsChargeWeight i j (f x)) :
    IsChargeWeight i j (∏ x ∈ A, f x) := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact admissible_one _ _ _
  | @insert x A hx ih =>
    rw [Finset.prod_insert hx]
    exact admissible_mul (hf _ (Finset.mem_insert_self ..))
      (ih fun a ha => hf _ (Finset.mem_insert_of_mem ha))

def homogeneous (T : Type) (e : Residual i j) (h : ℝ) : Weight T i j :=
  fun _ u => Real.exp (h * u e)

theorem admissible_homogeneous (T : Type) (e : Residual i j) (h : ℝ) :
    IsChargeWeight i j (homogeneous T e h) := by
  refine ⟨fun _ => ((EuclideanSpace.proj e).continuous.const_mul h).rexp.continuousOn,
    fun _ _ _ => Real.exp_pos _,fun t => ⟨convex_closedBall _ _,?_⟩⟩
  intro x _ y _ a b _ _ _
  simp only [homogeneous,Real.log_exp,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact le_of_eq (by ring)

structure Leg (T : Type) (i j : Fin N) where
  pos : T
  axis : Residual i j
  sign : Bool

namespace Leg

variable (l : Leg T i j)

def affine (u : Transverse i j) : ℝ := 1 + slope l.sign * u l.axis

theorem affine_bounds (u : Transverse i j) (hu : u ∈ Metric.closedBall 0 1) :
    1/2 ≤ l.affine u ∧ l.affine u ≤ 3/2 :=
  factor_bounds (0,l.axis) l.sign (fun _ => ⟨u,hu⟩)

theorem affine_pos (u : Transverse i j) (hu : u ∈ Metric.closedBall 0 1) :
    0 < l.affine u := lt_of_lt_of_le (by norm_num) (l.affine_bounds u hu).1

def weight : Weight T i j := by
  classical
  exact fun t u => if t = l.pos then l.affine u else 1

theorem admissible : IsChargeWeight i j l.weight := by
  classical
  refine ⟨fun t => ?_,fun t u hu => ?_,fun t => ?_⟩
  · unfold weight
    by_cases ht : t = l.pos
    · simp only [ht,ite_true]
      exact ((continuous_const (y := (1:ℝ))).add ((EuclideanSpace.proj l.axis).continuous.const_mul
        (slope l.sign))).continuousOn
    · simp only [ite_eq_right ht]
      exact continuousOn_const
  · by_cases ht : t = l.pos
    · simpa only [weight,ht,ite_true] using l.affine_pos u hu
    · simp [weight,ht]
  by_cases ht : t = l.pos
  · simp only [weight,ht,ite_true]
    refine ⟨convex_closedBall _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have he : l.affine (a • x + b • y) = a • l.affine x + b • l.affine y := by
      simp only [affine,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      linarith only [hab]
    dsimp only
    rw [he]
    exact strictConcaveOn_log_Ioi.concaveOn.2 (l.affine_pos x hx) (l.affine_pos y hy) ha hb hab
  · simp only [weight,ite_eq_right ht]
    exact concaveOn_const _ (convex_closedBall _ _)

def value (η : PeriodicConfig N T) : ℝ := 1 + slope l.sign * (η l.pos).val l.axis.val

theorem value_bounds (η : PeriodicConfig N T) :
    1/2 ≤ l.value η ∧ l.value η ≤ 3/2 :=
  l.affine_bounds _ (spinProj i j (η l.pos)).property

theorem continuous_value : Continuous l.value :=
  continuous_const.add (((EuclideanSpace.proj l.axis.val).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply l.pos))).const_mul _)

end Leg

variable [Fintype T]

def projected (g : Weight T i j) (u : T → Disc i j) : ℝ := ∏ t, g t (u t).val

def multiplier (g : Weight T i j) (η : PeriodicConfig N T) : ℝ :=
  projected g (fun t => spinProj i j (η t))

theorem continuous_projected {g : Weight T i j} (hg : IsChargeWeight i j g) :
    Continuous (projected g) :=
  continuous_finsetProd _ fun t _ => (hg.continuousOn t).comp_continuous
    (continuous_subtypeVal.comp (continuous_apply t)) (fun u => (u t).property)

theorem continuous_multiplier {g : Weight T i j} (hg : IsChargeWeight i j g) :
    Continuous (multiplier g) :=
  (continuous_projected hg).comp
    (continuous_pi fun t => (continuous_spinProj i j).comp (continuous_apply t))

theorem projected_pos {g : Weight T i j} (hg : IsChargeWeight i j g) (u : T → Disc i j) :
    0 < projected g u := Finset.prod_pos fun t _ => hg.positive t _ (u t).property

theorem multiplier_pos {g : Weight T i j} (hg : IsChargeWeight i j g) (η : PeriodicConfig N T) :
    0 < multiplier g η := projected_pos hg _

theorem projected_mul (f g : Weight T i j) (u : T → Disc i j) :
    projected (f*g) u = projected f u * projected g u := by
  simp only [projected,Pi.mul_apply,Finset.prod_mul_distrib]

theorem multiplier_mul (f g : Weight T i j) (η : PeriodicConfig N T) :
    multiplier (f*g) η = multiplier f η * multiplier g η :=
  projected_mul f g _

theorem projected_prod (A : Finset ι) (f : ι → Weight T i j) (u : T → Disc i j) :
    projected (∏ x ∈ A, f x) u = ∏ x ∈ A, projected (f x) u := by
  simp only [projected,Finset.prod_apply]
  rw [Finset.prod_comm]

theorem multiplier_prod (A : Finset ι) (f : ι → Weight T i j) (η : PeriodicConfig N T) :
    multiplier (∏ x ∈ A, f x) η = ∏ x ∈ A, multiplier (f x) η :=
  projected_prod A f _

theorem Leg.projected_weight (l : Leg T i j) (u : T → Disc i j) :
    projected l.weight u = l.affine (u l.pos).val := by
  classical
  exact Fintype.prod_ite_eq' l.pos (fun t => l.affine (u t).val)

theorem Leg.multiplier_weight (l : Leg T i j) (η : PeriodicConfig N T) :
    multiplier l.weight η = l.value η := l.projected_weight _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
