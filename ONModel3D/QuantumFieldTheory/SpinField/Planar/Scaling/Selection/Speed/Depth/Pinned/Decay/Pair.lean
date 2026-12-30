module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Decay.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Covariances of an internally invariant reading and its translates. The
two factors are separated by a plane between them, and each half decays
strictly faster than the inverse distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter StatisticalMechanics NonGaussian
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell (mirror)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Displacement (Invariant evenGain)
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum
open QFTInfra.LatticeMaximalCorrelation (axisReflection signedPermutation)
open Critical Critical.Vacuum
open Slab
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {B r : ℕ} {X : C(Ω,ℝ)}

/-- Centred invariant readings of a cube with controlled moments. -/
structure Regular (ν : ProbabilityMeasure Ω) (B r : ℕ) (X : C(Ω,ℝ)) : Prop where
  reads : DependsOn X (box r : Set Site)
  invariant : Invariant X
  centered : (∫ σ, X σ ∂ν.toMeasure) = 0
  grows : Grows ν B X

/-- The pairing with the reflection in the plane at height k/2 of the axis j. -/
@[expose] noncomputable def reflected (ν : ProbabilityMeasure Ω) (X : C(Ω,ℝ)) (j : Fin 3) (k : ℤ) : ℝ :=
  ∫ σ, X σ * X (σ ∘ axisReflection j k) ∂ν.toMeasure

private theorem bounded (X : C(Ω,ℝ)) : IsBoundedObservable X := ⟨X.continuous.measurable,‖X‖,fun σ => X.norm_coe_le_norm σ⟩

private theorem permuted (hν : IsFreeBoundaryState betaChi ν) (h : Regular ν B r X) (π : Equiv.Perm (Fin 3)) {e : Fin 3 → ℤ}
    (he : ∀ i, e i = 1 ∨ e i = -1) :
    Regular ν B r (X.comp ⟨fun σ => σ ∘ signedPermutation π e,continuous_cubic 2 π e⟩) := by
  have hp := (Threshold.reflected hν).1.cubic π e he
  refine ⟨fun σ τ hh => h.reads fun x hx => hh _ ?_,fun O σ τ hh => h.invariant O _ _ fun x => hh _,?_,fun m hm => ?_⟩
  · refine (PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_
    have h₁ := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hx (π i)
    change -(r:ℤ) ≤ e i * x (π i) ∧ e i * x (π i) ≤ r
    rcases he i with h₂ | h₂ <;> rw [h₂] <;> omega
  · have hh := integral_map hp.aemeasurable X.continuous.aestronglyMeasurable (μ := ν.toMeasure)
    rw [hp.map_eq] at hh
    exact hh.symm.trans h.centered
  · have hc : Continuous fun σ => |X σ|^m := X.continuous.abs.pow m
    have hh := integral_map hp.aemeasurable hc.aestronglyMeasurable (μ := ν.toMeasure)
    rw [hp.map_eq] at hh
    exact hh.symm.trans_le (h.grows m hm)

private theorem reflected_le (hν : IsFreeBoundaryState betaChi ν) (h : Regular ν B r X) (j : Fin 3) {e : ℤ}
    (he : e = 1 ∨ e = -1) (n : ℕ) :
    ∃ Y : C(Ω,ℝ), Regular ν B r Y ∧ reflected ν X j (e*(2*n)) ≤ mirror ν Y n ^ 2 := by
  let g := signedPermutation (Equiv.swap 2 j) fun _ => e
  have hp := (Threshold.reflected hν).1.cubic (Equiv.swap 2 j) (fun _ => e) fun _ => he
  let Y : C(Ω,ℝ) := X.comp ⟨fun σ => σ ∘ g,continuous_cubic 2 _ _⟩
  refine ⟨Y,permuted hν h _ fun _ => he,?_⟩
  have hs : e*e = 1 := by rcases he with h | h <;> rw [h] <;> rfl
  have hg (x : Site) : axisReflection 2 (2*n) (g x) = g (axisReflection j (e*(2*n)) x) := by
    funext i
    simp only [g,axisReflection,signedPermutation]
    by_cases hi : i = 2
    · subst hi
      rw [Function.update_self,Equiv.swap_apply_left,Function.update_self]
      linear_combination (-(2*n:ℤ)) * hs
    · have hj : Equiv.swap 2 j i ≠ j := fun hh => hi (by
        have := congrArg (Equiv.swap 2 j) hh
        rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this)
      rw [Function.update_of_ne hi,Function.update_of_ne hj]
      rfl
  let Z : C(Ω,ℝ) := X * X.comp ⟨fun σ => σ ∘ axisReflection j (e*(2*n)),continuous_pi fun _ => continuous_apply _⟩
  have hh := integral_map hp.aemeasurable Z.continuous.aestronglyMeasurable (μ := ν.toMeasure)
  rw [hp.map_eq] at hh
  have hI : reflected ν X j (e*(2*n)) = ∫ σ, Y σ * Y (σ ∘ axisReflection 2 (2*n)) ∂ν.toMeasure := by
    refine hh.trans (integral_congr_ae (.of_forall fun σ => ?_))
    change X (σ ∘ g) * X ((σ ∘ g) ∘ axisReflection j (e*(2*n))) = X (σ ∘ g) * X ((σ ∘ axisReflection 2 (2*n)) ∘ g)
    refine congrArg (X (σ ∘ g) * X ·) (funext fun x => ?_)
    exact congrArg σ (hg x).symm
  rw [hI,mirror]
  rcases le_total 0 (∫ σ, Y σ * Y (σ ∘ axisReflection 2 (2*n)) ∂ν.toMeasure) with h₀ | h₀
  · exact (Real.sq_sqrt h₀).ge
  · exact h₀.trans (sq_nonneg _)

/-- Decay of the reflected pairing on both sides of each axis. -/
theorem reflected_decay (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) :
    ∃ (ε C : ℝ) (k : ℕ), 0 < ε ∧ 0 ≤ C ∧ 1 ≤ k ∧ ∀ᶠ r : ℕ in atTop, ∀ X : C(Ω,ℝ), Regular ν B r X →
      ∀ (j : Fin 3) (e : ℤ), e = 1 ∨ e = -1 → ∀ n : ℕ, k*r ≤ n →
        reflected ν X j (e*(2*n)) ≤ C * (((r:ℝ)/n)^(1+ε))^2 := by
  obtain ⟨ε,A,hε,hA,k,hk⟩ := evenGain hν Current.bounded_twist
  obtain ⟨D,hD,hd⟩ := free_moment hν hB 1
  refine ⟨ε,(A*D)^2,max 1 k,hε,by positivity,le_max_left _ _,?_⟩
  filter_upwards [hk,hd,eventually_ge_atTop 1] with r h₁ h₂ hr X hX j e he n hn
  obtain ⟨Y,hY,h₃⟩ := reflected_le hν hX j he n
  have hb := bounded Y
  have hm : Integrable Y (freeCube r).toMeasure := Y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hbox : Stress.Fixed.Construction.Displacement.InBox ν r Y :=
    ⟨hb.1,Y.continuous.memLp_of_hasCompactSupport (.of_compactSpace _),hY.reads⟩
  have h₄ := h₁ Y hbox hY.invariant hY.centered n ((Nat.mul_le_mul_right r (le_max_right 1 k)).trans hn)
  have h₅ : Stress.Fixed.prediction Y r ≤ D := by
    refine (Stress.Fixed.Construction.prediction_le_integral hr hb.1 hm).trans ?_
    have := h₂ Y hb hY.reads hY.grows
    simpa only [pow_one] using this
  have h₆ : mirror ν Y n ≤ A*D*((r:ℝ)/n)^(1+ε) := h₄.trans
    ((mul_le_mul_of_nonneg_left h₅ (by positivity)).trans_eq (by ring))
  refine h₃.trans ((pow_le_pow_left₀ (Real.sqrt_nonneg _) h₆ 2).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
