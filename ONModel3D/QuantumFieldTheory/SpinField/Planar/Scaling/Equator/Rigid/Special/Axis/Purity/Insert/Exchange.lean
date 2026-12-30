module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Act
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A reading may be moved in time across the plane of a distant matrix. The
cost is the prediction of the difference of the reading at the two times, at
a wall that still avoids the matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (lower upper)
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Recovery.Plane.Sheet.Mirror.Time (Bounded Tested)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)

attribute [-instance] WithCStarModule.instCStarModuleComplex

local notation "evolve" => Equator.Loop.Time.Light.Plane.forward

/-- The reading at height s, or at height -s. -/
def above (F : Observable) (s : ℕ) : Observable := fun σ => F (shift (lift s) σ)
def below (F : Observable) (s : ℕ) : Observable := fun σ => F (shift (-lift s) σ)

variable {F : Observable} {r s R : ℕ}

theorem above_bounded (hF : IsBoundedObservable F) (s : ℕ) : IsBoundedObservable (above F s) := by
  obtain ⟨C,hC⟩ := hF.2
  exact ⟨hF.1.comp (continuous_shift _).measurable,C,fun σ => hC _⟩

theorem below_bounded (hF : IsBoundedObservable F) (s : ℕ) : IsBoundedObservable (below F s) := by
  obtain ⟨C,hC⟩ := hF.2
  exact ⟨hF.1.comp (continuous_shift _).measurable,C,fun σ => hC _⟩

private theorem box_add {u : Site} (hu : u ∈ box r) (h : r + s ≤ R) :
    lift s + u ∈ box R ∧ -lift s + u ∈ box R := by
  have hb := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hu
  constructor
  all_goals
    refine (PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_
    have hi := hb i
    fin_cases i
    · simp only [lift,Fin.zero_eta,Pi.add_apply,Pi.neg_apply,Pi.single_eq_same] at hi ⊢
      omega
    · simp only [lift,Fin.mk_one,Pi.add_apply,Pi.neg_apply] at hi ⊢
      rw [Pi.single_eq_of_ne (by decide)]
      omega
    · simp only [lift,Fin.reduceFinMk,Pi.add_apply,Pi.neg_apply] at hi ⊢
      rw [Pi.single_eq_of_ne (by decide)]
      omega

theorem above_depends (hd : DependsOn F (box r : Set Site)) (h : r + s ≤ R) :
    DependsOn (above F s) (box R : Set Site) := fun _ _ he => hd fun _ hu => he _ (box_add hu h).1

theorem below_depends (hd : DependsOn F (box r : Set Site)) (h : r + s ≤ R) :
    DependsOn (below F s) (box R : Set Site) := fun _ _ he => hd fun _ hu => he _ (box_add hu h).2

theorem below_lift (F : Observable) (a s : ℕ) (σ : Config) :
    below F s (shift (lift (a+s)) σ) = F (shift (lift a) σ) := by
  refine congrArg F (funext fun u => ?_)
  change σ (lift (a+s) + (-lift s + u)) = σ (lift a + u)
  congr 1
  rw [← add_assoc,show lift (a+s) + -lift s = lift a by
    simp only [lift,Nat.cast_add,Pi.single_add]
    abel]

theorem above_lift (F : Observable) (a s : ℕ) (σ : Config) :
    above F s (shift (lift (a+s)) σ) = F (shift (lift (a+s+s)) σ) :=
  congrArg F (shift_lift s (a+s) σ)

theorem flip_above (F : Observable) (s : ℕ) : flip (above F s) = below (flip F) s := by
  funext σ
  refine congrArg F (funext fun u => congrArg σ (funext fun i => ?_))
  change QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0 (lift s + u) i =
    (-lift s + QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0 u) i
  fin_cases i
  · simp [QFTInfra.Lattice.MaximalCorrelation.axisReflection,lift]
    ring
  · simp [QFTInfra.Lattice.MaximalCorrelation.axisReflection,lift]
  · simp [QFTInfra.Lattice.MaximalCorrelation.axisReflection,lift]

theorem flip_below (F : Observable) (s : ℕ) : flip (below F s) = above (flip F) s := by
  funext σ
  refine congrArg F (funext fun u => congrArg σ (funext fun i => ?_))
  change QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0 (-lift s + u) i =
    (lift s + QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0 u) i
  fin_cases i
  · simp [QFTInfra.Lattice.MaximalCorrelation.axisReflection,lift]
    ring
  · simp [QFTInfra.Lattice.MaximalCorrelation.axisReflection,lift]
  · simp [QFTInfra.Lattice.MaximalCorrelation.axisReflection,lift]

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {T T' : Whole ν →L[ℂ] Whole ν}

/-- First the reading, then the matrix after the time s. -/
def early (hF : IsBoundedObservable F) (T : Whole ν →L[ℂ] Whole ν) (a s c : ℕ) :
    Whole ν →L[ℂ] Whole ν := sandwich hν hF a s * (T * evolve hν ^ (c+s))

/-- First the matrix, then the reading after the time s. -/
def late (hF : IsBoundedObservable F) (T : Whole ν →L[ℂ] Whole ν) (a s c : ℕ) :
    Whole ν →L[ℂ] Whole ν := evolve hν ^ (a+s) * (T * sandwich hν hF s c)

theorem evolve_adjoint (n : ℕ) : (evolve hν ^ n).adjoint = evolve hν ^ n := by
  rw [← ContinuousLinearMap.star_eq_adjoint,star_pow,ContinuousLinearMap.star_eq_adjoint,
    Equator.Loop.Time.Light.Plane.forward_adjoint]

private theorem adjoint_sub (A B : Whole ν →L[ℂ] Whole ν) :
    (A - B).adjoint = A.adjoint - B.adjoint := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_
  rw [sub_apply,sub_apply,inner_sub_left,inner_sub_right,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]

theorem early_adjoint (hF : IsBoundedObservable F) (a s c : ℕ) :
    (early hν hF T a s c).adjoint = late hν (flip_bounded hF) (star T) c s a := by
  rw [early,late,← ContinuousLinearMap.star_eq_adjoint,star_mul,star_mul,
    ContinuousLinearMap.star_eq_adjoint (evolve hν ^ (c+s)),evolve_adjoint,
    ContinuousLinearMap.star_eq_adjoint (sandwich hν hF a s),sandwich_adjoint,mul_assoc]

theorem late_adjoint (hF : IsBoundedObservable F) (a s c : ℕ) :
    (late hν hF T a s c).adjoint = early hν (flip_bounded hF) (star T) c s a := by
  rw [early,late,← ContinuousLinearMap.star_eq_adjoint,star_mul,star_mul,
    ContinuousLinearMap.star_eq_adjoint (evolve hν ^ (a+s)),evolve_adjoint,
    ContinuousLinearMap.star_eq_adjoint (sandwich hν hF s c),sandwich_adjoint,mul_assoc]

variable {hν} {side : Bool} {j : Fin 3} {m : ℤ} {a c : ℕ}

theorem plays_early (hF : IsBoundedObservable F) (hd : DependsOn F (box r : Set Site))
    (z : Tested hν side j m T) (ha : r ≤ a) (hs : r + 1 ≤ s) :
    Plays (early hν hF T a s c) ((a+s)+(c+s)) fun σ =>
      (below F s (shift (lift (a+s)) σ) : ℂ) * z.value (shift (lift (a+s)) σ) := by
  have h₁ := Plays.sandwich hν hF (hd.mono fun _ h => box_band h) ha (show r ≤ s by omega)
  have h₂ := Plays.block z.toBlock (Plays.forward hν (c+s)) (by omega) measurable_const
  refine (h₁.mul h₂).congr (funext fun σ => ?_)
  rw [below_lift,mul_one]

theorem plays_late (hF : IsBoundedObservable F) (hd : DependsOn F (box r : Set Site))
    (z : Tested hν side j m T) (hc : r ≤ c) (hs : r + 1 ≤ s) :
    Plays (late hν hF T a s c) ((a+s)+(c+s)) fun σ =>
      (above F s (shift (lift (a+s)) σ) : ℂ) * z.value (shift (lift (a+s)) σ) := by
  have h₁ := Plays.sandwich hν hF (hd.mono fun _ h => box_band h) (show r ≤ s by omega) hc
  have hl : Measurable[observed 2 (upper 0 1)] fun σ => (F (shift (lift s) σ) : ℂ) := by
    refine Complex.measurable_ofReal.comp (measurable_observed (measurable_lift hF s) fun σ τ he =>
      hd fun u hu => he _ ?_)
    have := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hu 0
    change 1 ≤ (lift s + u) 0
    simp only [lift,Pi.add_apply,Pi.single_eq_same]
    omega
  have h₂ := Plays.block z.toBlock h₁ (by omega) hl
  have h₃ := (Plays.forward hν (a+s)).mul h₂
  rw [show (a+s)+(s+c) = (a+s)+(c+s) by omega] at h₃
  refine h₃.congr (funext fun σ => ?_)
  rw [one_mul,mul_comm]
  rfl

/-- Both orders of a reading and a distant matrix contraction. -/
theorem exchange_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r s R a c : ℕ) (j : Fin 3) (m : ℤ) (side : Bool), r + 1 ≤ s → r + s ≤ R →
      r ≤ a → r ≤ c → 16*R ≤ a+s → 16*R ≤ c+s → j ≠ 0 → 16*(R:ℤ) ≤ (if side then m else -m) →
      ∀ (F : Observable) (hF : IsBoundedObservable F), DependsOn F (box r : Set Site) →
      ∀ (T : Whole ν →L[ℂ] Whole ν), Nonempty (Tested hν side j m T) →
        Nonempty (Tested hν side j m (star T)) →
        ‖early hν hF T a s c - late hν hF T a s c‖ ≤ C * prediction (below F s - above F s) R ∧
        ‖late hν hF T a s c‖ ≤ C * prediction (above F s) R := by
  obtain ⟨C,hC,h⟩ := joint_bound hν ht
  refine ⟨C,hC,?_⟩
  rintro r s R a c j m side hs hR ha hc haR hcR hj hm F hF hd T ⟨z⟩ ⟨z'⟩
  have hfd := flip_depends hd
  have hfb := flip_bounded hF
  have e₁ := plays_early (c := c) hF hd z ha hs
  have e₂ := plays_late (a := a) hF hd z hc hs
  have f₁ := plays_late (a := c) hfb hfd z' ha hs
  have f₂ := plays_early (c := a) hfb hfd z' hc hs
  constructor
  · refine h R (a+s) (c+s) j m side (by omega) haR hcR hj hm (below F s - above F s)
      ((below_bounded hF s).sub (above_bounded hF s)) ?_ T (star T) _ z z' ?_ ?_
    · exact fun σ τ he => congrArg₂ (· - ·) (below_depends hd hR he) (above_depends hd hR he)
    · refine (e₁.sub e₂).congr (funext fun σ => ?_)
      rw [Pi.sub_apply,Complex.ofReal_sub,sub_mul]
    · rw [adjoint_sub,early_adjoint,late_adjoint]
      refine (f₁.sub f₂).congr (funext fun σ => ?_)
      have he : flip (below F s - above F s) = above (flip F) s - below (flip F) s := by
        rw [← flip_below,← flip_above]
        rfl
      rw [he,Pi.sub_apply,Complex.ofReal_sub,sub_mul]
  · refine h R (a+s) (c+s) j m side (by omega) haR hcR hj hm (above F s) (above_bounded hF s)
      (above_depends hd hR) T (star T) _ z z' e₂ ?_
    rw [late_adjoint]
    refine f₂.congr (funext fun σ => ?_)
    rw [flip_above]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
