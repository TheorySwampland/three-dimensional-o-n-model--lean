module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.BondPlane
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field

/-! Dyadic tori in a homogeneous field. A signed coordinate permutation
preserves the total field. Across a bond plane the field splits into two
reflected factors and the zero-field positivity theorem applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open MeasureTheory Filter Periodic StatMech.FrontierA
open scoped Topology
open QFTInfra.LatticeMaximalCorrelation (axisReflection signedPermutation)
open QuantumFieldTheory.SpinField.Critical
  (PreservesBonds HasCubicSymmetry ContinuousReflection integral_torusLaw_affine
    dyadicReindex project_signedPermutation preservesBonds_dyadic continuous_cubic
    bond_torusLaw_nonneg project_bond eventually_height_lt continuousReflection_of_tendsto)
open QuantumFieldTheory.SpinField.Critical.Activation
  (fieldState fieldLaw fieldFactor_pos integral_fieldLaw total)

variable {N : ℕ+} {β : ℝ} {k : ℕ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_fieldLaw_affine {T : Type} [AddCommGroup T] [Fintype T]
    (p : Site →+ T) (d : T ≃+ T) (π : Equiv.Perm (Fin 3))
    (hd : PreservesBonds p d π) (a : T) (β : ℝ) (e : Fin N) (h : ℝ)
    (G : PeriodicConfig N T → ℝ) :
    (∫ η, G (fun x => η (a + d x)) ∂(fieldLaw β p e h).toMeasure) =
      ∫ η, G η ∂(fieldLaw β p e h).toMeasure := by
  have ht (η : PeriodicConfig N T) : total e (fun x => η (a + d x)) = total e η :=
    (d.toEquiv.trans (Equiv.addLeft a)).sum_comp (fun x => (η x).val e)
  have he := integral_torusLaw_affine p d π hd a β (fun η => G η * Real.exp (h * total e η))
  simp only [ht] at he
  rw [integral_fieldLaw, integral_fieldLaw, he]

theorem cubic_fieldState (β : ℝ) (k : ℕ) (e : Fin N) (h : ℝ) :
    HasCubicSymmetry (fieldState β (dyadicProjection k) e h) := by
  intro π ε hε
  let R (σ : SpinConfiguration N) := σ ∘ signedPermutation π ε
  let d := dyadicReindex k π ε hε
  let p := dyadicProjection k
  have hr : Continuous R := continuous_cubic N π ε
  have hR (η : Config N k) : R (extendPeriod p η) = extendPeriod p (fun x => η (0 + d x)) := by
    funext x
    exact congrArg η ((project_signedPermutation k π ε hε x).trans (zero_add _).symm)
  have hm : (fieldState β p e h).map R = fieldState β p e h := by
    apply ext_of_observe
    intro S F
    rw [ProbabilityMeasure.toMeasure_map, integral_map hr.measurable.aemeasurable
      (observe F).continuous.aestronglyMeasurable]
    have hc : Continuous fun σ => observe F (R σ) := (observe F).continuous.comp hr
    rw [fieldState, integral_periodLaw _ _ hc, integral_periodLaw _ _ (observe F).continuous]
    simp only [hR]
    exact integral_fieldLaw_affine p d π.symm (preservesBonds_dyadic k π ε hε)
      0 β e h (fun η => observe F (extendPeriod p η))
  exact ⟨hr.measurable, congrArg ProbabilityMeasure.toMeasure hm⟩

theorem bond_fieldLaw_nonneg (hβ : 0 ≤ β) (e : Fin N) (h : ℝ) (i : Fin 3)
    (F : Config N k → ℝ) (hc : Continuous F)
    (hd : DependsOn F {x | isingTorusInLowerHalf i x}) :
    0 ≤ ∫ η, F η * F (η ∘ isingTorusReflectSite i)
      ∂(fieldLaw β (dyadicProjection k) e h).toMeasure := by
  let W (η : Config N k) := ∑ x : Half k i, (η x.val).val e
  have hw : Continuous W := continuous_finsetSum _ fun x _ =>
    Periodic.continuous_component e x.val
  have ht (η : Config N k) : total e η = W η + W (η ∘ isingTorusReflectSite i) := by
    rw [total, ← Equiv.sum_comp (halfEquiv k i) (fun x => (η x).val e), Fintype.sum_sum_type]
    rfl
  let G (η : Config N k) := F η * Real.exp (h * W η)
  have hg : Continuous G := hc.mul (hw.const_mul _).rexp
  have hdg : DependsOn G {x | isingTorusInLowerHalf i x} := by
    intro η ζ he
    have hW : W η = W ζ := Finset.sum_congr rfl fun x _ => by rw [he x.val x.property]
    simp only [G, hd he, hW]
  rw [integral_fieldLaw]
  refine div_nonneg ((bond_torusLaw_nonneg hβ i G hg hdg).trans_eq ?_) (fieldFactor_pos _ _ _ _).le
  apply integral_congr_ae
  filter_upwards with η
  rw [ht, mul_add, Real.exp_add]
  exact mul_mul_mul_comm _ _ _ _

theorem bondPlane_of_dyadic (hβ : 0 ≤ β) (e : Fin N)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {h : ℕ → ℝ}
    (hu : Tendsto (fun n => fieldState β (dyadicProjection (φ n)) e (h n)) atTop (𝓝 ν))
    (i : Fin 3) : ContinuousReflection ν {x | 0 ≤ x i} (axisReflection i (-1)) := by
  apply continuousReflection_of_tendsto hu
  intro A hA hH F hc hd
  have hh : ∀ᶠ k : ℕ in atTop, ∀ x ∈ A, isingTorusInLowerHalf i (dyadicProjection k x) := by
    apply (eventually_all_finite hA).mpr
    intro x hx
    exact eventually_height_lt (x := x i) (hH hx)
  filter_upwards [hφ.eventually hh] with n hn
  let p := dyadicProjection (φ n)
  have he (η : Config N (φ n)) :
      extendPeriod p η ∘ axisReflection i (-1) = extendPeriod p (η ∘ isingTorusReflectSite i) :=
    funext fun x => congrArg η (project_bond (φ n) i x)
  have hg : Continuous fun σ => F σ * F (σ ∘ axisReflection i (-1)) :=
    hc.mul (hc.comp (continuous_pi fun x => continuous_apply (axisReflection i (-1) x)))
  rw [fieldState, integral_periodLaw p _ hg]
  simp only [he]
  apply bond_fieldLaw_nonneg hβ e (h n) i (F ∘ extendPeriod p) (hc.comp (continuous_extendPeriod N p))
  intro η ζ heq
  exact hd (fun x hx => heq (p x) (hn x hx))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
