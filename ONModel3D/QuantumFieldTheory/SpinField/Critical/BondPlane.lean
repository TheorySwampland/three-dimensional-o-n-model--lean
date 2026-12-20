module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WholePlane
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dirichlet

/-! Reflection across the bond plane between coordinates -1 and 0.
The two cuts of a dyadic torus contribute a single positive kernel on
the space of half-configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open StatMech.FrontierA StatisticalMechanics.PhaseDiagram.Periodic
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {k : ℕ} {β : ℝ}

theorem project_bond (k : ℕ) (i : Fin 3) (x : Site) :
    dyadicProjection k (axisReflection i (-1) x) =
      isingTorusReflectSite i (dyadicProjection k x) := by
  have he (z : ZMod (2^(k+2))) : isingTorusReflectCoord z = -1 - z := by
    have hz := z.val_lt
    unfold isingTorusReflectCoord
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one,
      ZMod.natCast_zmod_val, zero_sub]
  funext j
  by_cases hj : j = i <;>
    simp [dyadicProjection,axisReflection,isingTorusReflectSite,hj,he]

theorem bond_torusLaw_nonneg (hβ : 0 ≤ β) (i : Fin 3)
    (F : Config N k → ℝ) (hc : Continuous F)
    (hd : DependsOn F {x | isingTorusInLowerHalf i x}) :
    0 ≤ ∫ ω, F ω * F (ω ∘ isingTorusReflectSite i)
      ∂(torusLaw N β (dyadicProjection k)).toMeasure := by
  let X (ω : Config N k) := F ω * F (ω ∘ isingTorusReflectSite i)
  have hx : Continuous X := hc.mul (hc.comp
    (continuous_pi fun x => continuous_apply (isingTorusReflectSite i x)))
  let J := joinSpins N (halfEquiv k i)
  let A (η : HalfConfig N k i) := F (J (η,η))
  have ha : Continuous A := by
    apply hc.comp
    apply continuous_pi
    intro x
    obtain ⟨u|u,rfl⟩ := (halfEquiv k i).surjective x <;>
      simp only [J,joinSpins_left,joinSpins_right] <;> exact continuous_apply _
  have h1 (η ζ : HalfConfig N k i) : F (J (η,ζ)) = A η := by
    apply hd
    intro x hx
    let u : Half k i := ⟨x,hx⟩
    exact (joinSpins_left (halfEquiv k i) η ζ u).trans (joinSpins_left (halfEquiv k i) η η u).symm
  have h2 (η ζ : HalfConfig N k i) : F (J (η,ζ) ∘ isingTorusReflectSite i) = A ζ := by
    apply hd
    intro x hx
    let u : Half k i := ⟨x,hx⟩
    exact (joinSpins_right (halfEquiv k i) η ζ u).trans
      (joinSpins_left (halfEquiv k i) ζ ζ u).symm
  let g : C(HalfConfig N k i,ℝ) := ⟨A,ha⟩ * halfWeight β 0
  let b := boundaryFeature (0 : HalfField N k i)
  have hm := joinSpins_preserving N (halfEquiv k i)
  have hi := (hx.mul (continuous_shiftedWeight β 0)).integrable_of_hasCompactSupport
    (μ := spinProduct N (DyadicTorus k)) (.of_compactSpace _)
  apply nonneg_of_mul_nonneg_left _ (shiftedPartition_zero_pos N k β)
  rw [← integral_shiftedWeight_zero β X, ← hm.integral_comp' (fun ω => X ω * shiftedWeight β 0 ω)]
  refine le_of_le_of_eq ?_ (integral_prod _ (hm.integrable_comp_of_integrable hi)).symm
  refine (ReflectionKernel.integral_nonneg (spinProduct N (Half k i)) hβ b g).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with η
  apply integral_congr_ae
  filter_upwards with ζ
  change g η * g ζ * Real.exp (β * ∑ q, b q η * b q ζ) =
    F (J (η,ζ)) * F (J (η,ζ) ∘ isingTorusReflectSite i) * shiftedWeight β 0 (J (η,ζ))
  rw [h1,h2,shiftedWeight_factor β 0 η ζ]
  change A η * halfWeight β 0 η * (A ζ * halfWeight β 0 ζ) * _ =
    A η * A ζ * (halfWeight β 0 η * halfWeight β 0 ζ *
      Real.exp (β * ∑ q, b q η * b q ζ))
  ring

theorem bondPlane_of_dyadic {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {t : ℕ → ℝ} (ht : ∀ᶠ j in atTop, 0 ≤ t j)
    (hu : Tendsto (fun k => torusState N (t k) (dyadicProjection (φ k))) atTop (𝓝 ν))
    (i : Fin 3) : ContinuousReflection ν {x | 0 ≤ x i} (axisReflection i (-1)) := by
  apply continuousReflection_of_tendsto hu
  intro A hA hH F hc hd
  have hh : ∀ᶠ k : ℕ in atTop, ∀ x ∈ A, isingTorusInLowerHalf i (dyadicProjection k x) := by
    apply (eventually_all_finite hA).mpr
    intro x hx
    exact eventually_height_lt (x := x i) (hH hx)
  filter_upwards [hφ.eventually hh,ht] with j hj hβ
  let p := dyadicProjection (φ j)
  have he (η : Config N (φ j)) :
      extendPeriod p η ∘ axisReflection i (-1) = extendPeriod p (η ∘ isingTorusReflectSite i) :=
    funext fun x => congrArg η (project_bond (φ j) i x)
  have hg : Continuous fun σ => F σ * F (σ ∘ axisReflection i (-1)) :=
    hc.mul (hc.comp (continuous_pi fun x => continuous_apply (axisReflection i (-1) x)))
  rw [torusState, integral_periodLaw p _ hg]
  simp only [he]
  apply bond_torusLaw_nonneg hβ i (F ∘ extendPeriod p) (hc.comp (continuous_extendPeriod N p))
  intro η ζ h
  exact hd (fun x hx => h (p x) (hj x hx))

/-- All site and bond reflections in all three directions, on the
finite-support L² interface of the maximal correlation estimate. -/
theorem axis_of_dyadic {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {t : ℕ → ℝ} (ht : ∀ᶠ j in atTop, 0 ≤ t j)
    (hu : Tendsto (fun k => torusState N (t k) (dyadicProjection (φ k))) atTop (𝓝 ν))
    (hs : IsTranslationInvariant ν) (i : Fin 3) (b : ℤ) :
    QFTInfra.LatticeMaximalCorrelation.ReflectionPositive ν.toMeasure
      {x | b ≤ 2 * x i} (axisReflection i b) :=
  axis_all_offsets hs (cubic_of_tendsto hu (Eventually.of_forall fun _ => cubic_torus N _ _))
    i (wholePlane_of_dyadic hφ hu i) (bondPlane_of_dyadic hφ ht hu i) b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
