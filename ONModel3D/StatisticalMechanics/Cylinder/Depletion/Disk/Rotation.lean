module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Weight
import Mathlib.Tactic.Ring

/-! Transfer a single path visit between two spin components. Differentiating
the product of their one-coordinate primitives gives the difference of the
two sweeps. The other components may carry an arbitrary continuous weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk

open Function Filter MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (turn turn_apply turn_zero generator hasDerivAt_turn_coord
  Fixed Changes integral_turn continuous_turn)
open PhaseDiagram.Length (pole_apply inner_pole)
open FixedCenter.Large.Wick (sweep flux continuous_flux continuous_sweep hasDerivAt_flux
  sweep_eq_flux)

variable {I : Type} {N : ℕ+} {a b : Fin N} {u : (I → Spin N) → ℝ}
  {f g : (I → ℝ) → ℝ}

def coord (a : Fin N) (σ : I → Spin N) (i : I) : ℝ := (σ i).val a

theorem continuous_coord (a : Fin N) : Continuous (coord (I := I) a) :=
  continuous_pi fun i =>
    (EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))

private theorem integral_changes [Fintype I] {A B : (I → Spin N) → ℝ} {r : I → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hAB : Changes a b r A B) :
    ∫ σ, B σ ∂prior I N = 0 := by
  have h := Infrared.hasDerivAt_integral_compact (μ := prior I N)
    (fun t σ => A (turn a b r t σ)) (fun t σ => B (turn a b r t σ))
    (fun _ => hA.comp ((continuous_turn a b r).comp (continuous_const.prodMk continuous_id)))
    (hB.comp (continuous_turn a b r)) hAB 0
  have hz := h.unique ((hasDerivAt_const (0 : ℝ) (∫ σ, A σ ∂prior I N)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => integral_turn a b r t A))
  simpa only [turn_zero] using hz

variable [DecidableEq I]

private theorem changes_flux (a b k : Fin N) (i : I) (hf : Continuous f)
    (t : ℝ) (σ : I → Spin N) :
    let T := turn a b (Pi.single i 1)
    HasDerivAt (fun z => flux i f (coord k (T z σ)))
      (f (coord k (T t σ)) * (generator a b).op (T t σ i).val k) t := by
  let T := turn a b (Pi.single i 1)
  have he (z : ℝ) :
      update (coord k σ) i ((T z σ i).val k) = coord k (T z σ) := by
    funext j
    by_cases h : j = i
    · subst j
      rw [update_self]
      rfl
    rw [update_of_ne h]
    simp only [coord, T, turn_apply, Pi.single_eq_of_ne h, mul_zero,
      Infrared.Generator.rotation_zero_apply]
  have hd := (hasDerivAt_flux i hf (coord k σ) ((T t σ i).val k)).comp t
    (hasDerivAt_turn_coord a b k (Pi.single i 1) t σ i)
  change HasDerivAt (fun z => flux i f (coord k (T z σ))) _ t
  simp only [comp_def, Pi.single_eq_same, one_mul, show turn a b (Pi.single i 1) = T from rfl,
    he] at hd
  exact hd

theorem transfer [Fintype I] (hab : a ≠ b) (hu : Continuous u) (hfix : Fixed a b u)
    (i : I) (hf : Continuous f) (hg : Continuous g) :
    (∫ σ, u σ * (g (coord b σ) * sweep i f (coord a σ)) ∂prior I N) =
      ∫ σ, u σ * (sweep i g (coord b σ) * f (coord a σ)) ∂prior I N := by
  let A (σ : I → Spin N) := u σ * (flux i f (coord a σ) * flux i g (coord b σ))
  let L (σ : I → Spin N) := u σ * (g (coord b σ) * sweep i f (coord a σ))
  let R (σ : I → Spin N) := u σ * (sweep i g (coord b σ) * f (coord a σ))
  have ca := continuous_coord (I := I) a
  have cb := continuous_coord (I := I) b
  have hA : Continuous A := hu.mul (((continuous_flux i hf).comp ca).mul
    ((continuous_flux i hg).comp cb))
  have hL : Continuous L := hu.mul ((hg.comp cb).mul ((continuous_sweep i hf).comp ca))
  have hR : Continuous R := hu.mul (((continuous_sweep i hg).comp cb).mul (hf.comp ca))
  have hd : Changes a b (Pi.single i 1) A (fun σ => L σ - R σ) := by
    intro t σ
    have h₁ := changes_flux a b a i hf t σ
    have h₂ := changes_flux a b b i hg t σ
    simp only [A, L, R, hfix _ _ _, sweep_eq_flux]
    refine ((h₁.mul h₂).const_mul (u σ)).congr_deriv ?_
    simp [coord, generator, Infrared.planeGenerator_apply, inner_pole, pole_apply, hab, hab.symm]
    ring
  have hz := integral_changes (B := fun σ => L σ - R σ) hA (hL.sub hR) hd
  rw [integral_sub (hL.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hR.integrable_of_hasCompactSupport (.of_compactSpace _))] at hz
  exact sub_eq_zero.mp hz

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk
end
