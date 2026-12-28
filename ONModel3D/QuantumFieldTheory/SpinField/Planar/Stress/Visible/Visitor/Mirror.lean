module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Packet

/-!
# The reflected lattice packet

A general height uses a site or a bond mirror. The action on the
individual local readings uses the reflection through the origin,
so each observation radius and each prediction bound is preserved.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (level level_limit planeMirror Below mirrorSquare)
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)

namespace Packet

variable {m : ℕ} {n : ℕ → ℕ} {y : Config 2 m} {r M : Fin m → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {C ρ : ℝ}

private theorem origin_box {x : Site} {d : ℕ} (hx : x ∈ box d) :
    (Normal.axis 0).mirror 0 x ∈ box d := by
  have he := ((Normal.axis 0).mirror_isometry 0).dist_eq x 0
  rw [show (Normal.axis 0).mirror 0 0 = 0 by simp, dist_zero_right,dist_zero_right] at he
  exact mem_box_norm.mpr (he.le.trans (mem_box_norm.mp hx))

def reflected (P : Packet n y r M) (hn : Tendsto n atTop atTop) (hρ : 0 < ρ) :
    Packet n (planeMirror ρ ∘ y) r M where
  x j := axisReflection 0 (level ρ (n j)) ∘ P.x j
  q := P.q
  X j i σ := P.X j i (σ ∘ (Normal.axis 0).mirror 0)
  place := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hp := tendsto_pi_nhds.mp P.place i
    have hh := (Mirror.frame_continuous.continuousAt.tendsto.comp hp).add
      (((level_limit hρ).comp hn).smul_const axisTime)
    simp only [Function.comp_apply, Sphere.position_mirror]
    exact hh
  rad := P.rad
  bounded := by
    filter_upwards [P.bounded] with j hj i
    obtain ⟨hc,E,hE⟩ := hj i
    exact ⟨hc.comp (Measurable.of_eval fun t => measurable_pi_apply _),E,fun _ => hE _⟩
  support := by
    filter_upwards [P.support] with j hj i σ τ hστ
    exact hj i fun x hx => hστ _ (origin_box hx)
  cost := by
    filter_upwards [P.cost] with j hj i
    rw [prediction_mirror]
    exact hj i

private theorem mirror_add (t : ℤ) (x v : Site) :
    axisReflection 0 t x + (Normal.axis 0).mirror 0 v = axisReflection 0 t (x+v) := by
  rw [Normal.axis_mirror]
  funext i
  by_cases hi : i = 0
  · subst i
    simp [axisReflection]
    ring
  · simp [axisReflection,hi]

theorem value_reflected (P : Packet n y r M) (hn : Tendsto n atTop atTop)
    (hρ : 0 < ρ) (j : ℕ) (σ : SpinConfiguration 2) :
    (P.reflected hn hρ).value j σ = P.value j (σ ∘ axisReflection 0 (level ρ (n j))) := by
  simp only [value_apply, reflected]
  refine Finset.prod_congr rfl fun i _ => congrArg (P.X j i) ?_
  funext v
  simp only [Function.comp_apply,QFTInfra.LatticeMaximalCorrelation.translate,mirror_add]

theorem mirror_bound (P : Packet n y r M) (hc : Compact.ProductControl ν C) (hC : 0 < C)
    (hn : Tendsto n atTop atTop) (hρ : 0 < ρ) (hr : ∀ i, 0 < r i)
    (hd : Apart (Fin.append y (planeMirror ρ ∘ y)) (Fin.append r r)) :
    ∀ᶠ j in atTop, mirrorSquare ν (level ρ (n j)) (P.value j) ≤
        (C^m * ∏ i, M i)^2 := by
  have hr' (i) : 0 < Fin.append r r i := by
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hr i
    | right i => simpa only [Fin.append_right] using hr i
  filter_upwards [P.pairing_bound (P.reflected hn hρ) hc hC hn hr' hd] with j hj
  refine (le_abs_self _).trans ?_
  rw [mul_pow,sq,sq]
  simpa only [pairing, value_reflected, mirrorSquare, pow_add, sq] using hj

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
