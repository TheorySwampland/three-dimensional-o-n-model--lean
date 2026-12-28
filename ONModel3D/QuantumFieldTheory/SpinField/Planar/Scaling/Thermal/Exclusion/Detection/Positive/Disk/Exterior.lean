module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Rank
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Opposite

/-! Exterior multipliers and signed product insertions on a cut.
These tests depend only on the zero plane and the upper half-space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

open Positive.Opposite (turn reverse)
open Stiffness.Markov (mirror mirror_apply mirror_level)

def exterior (h : ℕ) := plane 0 \ (square h : Set Site)

abbrev Exterior (h : ℕ) := {U : Observable // DependsOn U (exterior h)}

def unit (h : ℕ) : Exterior h := ⟨1,fun _ _ _ => rfl⟩

def product (U : Exterior h) (f : Test (Patch h)) : Observable :=
  U.val * f.comp (coord h)

def weight (h : ℕ) : Observable := element (h := h) 1 1

def vector (U : Exterior h) (f : Test (Patch h)) : Observable :=
  U.val * element 1 f

theorem vector_apply (U : Exterior h) (f : Test (Patch h)) (σ : SpinConfiguration 2) :
    vector U f σ = product U f σ * weight h σ := by
  change U.val σ * (f (coord h σ) * _ / bottom h σ) =
    (U.val σ * f (coord h σ)) * ((1:ℝ) * _ / bottom h σ)
  ring

theorem fixed_on (U : Exterior h) (σ : SpinConfiguration 2) : U.val (turn σ) = U.val σ := by
  refine U.property fun x hx => ?_
  change σ (mirror 2 0 x) = σ x
  rw [mirror_level (show x ∈ Stiffness.Markov.level 2 0 from hx.1)]

theorem before (f g : Test (Patch h)) :
    DependsOn (reverse (element f g)) (Stiffness.Markov.lower 2 0) := by
  intro σ τ e
  let s := project h (turn σ)
  let t := project h (turn τ)
  have hst (x : ↥(box (4*(2*h)))) (hx : 0 ≤ x.val 2) : s x = t x := by
    refine e (mirror 2 0 x.val) ?_
    change mirror 2 0 x.val 2 ≤ 0
    rw [mirror_apply]
    omega
  have ha (x : Config (Patch h)) :
      fold (cube h) (overwrite (embed h) s x) = fold (cube h) (overwrite (embed h) t x) := by
    refine Opposite.folds fun z hz => ?_
    by_cases hm : z ∈ Set.range (embed h)
    · obtain ⟨u,rfl⟩ := hm
      rw [overwrite_at,overwrite_at]
    rw [overwrite_outside _ _ _ hm,overwrite_outside _ _ _ hm,hst _ hz]
  have hc : Square.column h (turn σ) = Square.column h (turn τ) := by
    ext x
    change amplitude (cube h) (energy h) (overwrite (embed h) s x) =
      amplitude (cube h) (energy h) (overwrite (embed h) t x)
    rw [amplitude,amplitude,ha]
  have hu : coord h (turn σ) = coord h (turn τ) :=
    funext fun x => hst _ (Finset.mem_filter.mp x.property).2.ge
  have hv : bottom h (turn σ) = bottom h (turn τ) := by
    change amplitude (cube h) (energy h) s = amplitude (cube h) (energy h) t
    rw [amplitude,amplitude,Opposite.folds hst]
  change element f g (turn σ) = element f g (turn τ)
  simp only [element,ContinuousMap.coe_mk,hu,hc,hv]

theorem exterior_before (U : Exterior h) :
    DependsOn (reverse U.val) (Stiffness.Markov.lower 2 0) := by
  intro σ τ he
  rw [show reverse U.val σ = _ from fixed_on U σ,show reverse U.val τ = _ from fixed_on U τ]
  exact U.property fun x hx => he _ (show x 2 ≤ 0 from (show x 2 = 0 from hx.1).le)

theorem vector_before (U : Exterior h) (f : Test (Patch h)) :
    DependsOn (reverse (vector U f)) (Stiffness.Markov.lower 2 0) := by
  intro σ τ e
  exact congrArg₂ (· * ·) (exterior_before U e) (before 1 f e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
