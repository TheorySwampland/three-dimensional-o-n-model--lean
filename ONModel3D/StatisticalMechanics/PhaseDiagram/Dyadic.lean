module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import Mathlib.Data.ZMod.Basic

/-! Cubic tori of side `2^(k+2)`. Every cluster point is stationary, obeys
the full Gibbs condition, and has all internal orthogonal symmetries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {T : Type} [AddCommGroup T] [Fintype T]
  {ν : ProbabilityMeasure (SpinConfiguration N)}

abbrev DyadicTorus (k : ℕ) := Fin 3 → ZMod (2^(k+2))

def dyadicProjection (k : ℕ) : Site →+ DyadicTorus k where
  toFun x i := (x i : ZMod (2^(k+2)))
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

theorem dyadicProjection_step (k : ℕ) (i : Fin 3) :
    dyadicProjection k (Pi.single i 1) = Pi.single i 1 := by
  funext j
  by_cases hi : j = i <;> simp [dyadicProjection,hi]

theorem eventually_injOn_dyadic (S : Finset Site) :
    ∀ᶠ k in atTop, Set.InjOn (dyadicProjection k) (S : Set Site) := by
  have hb : ∀ᶠ k : ℕ in atTop, ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin 3,
      (y i - x i).natAbs < 2^(k+2) := by
    apply (eventually_all_finset _).mpr
    intro x _
    apply (eventually_all_finset _).mpr
    intro y _
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop (y i - x i).natAbs] with k hk
    exact lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := k+2))
  filter_upwards [hb] with k hk x hx y hy he
  funext i
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) (2^(k+2))).mp (congrFun he i)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by simpa using hk x hx y hy i))).symm

theorem rotate_torusState (β : ℝ) (p : Site →+ T)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    rotateLaw U (torusState N β p) = torusState N β p := by
  let R : PeriodicConfig N T ≃ₜ PeriodicConfig N T := Homeomorph.piCongrRight fun _ => rotateSpin U
  have hr : MeasurePreserving R (spinProduct N T) (spinProduct N T) :=
    measurePreserving_pi (fun _ : T => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => rotateSpin U) (fun _ => rotateSpin_measurePreserving U)
  have hw (η : PeriodicConfig N T) : torusWeight β p (R η) = torusWeight β p η := by
    unfold torusWeight torusEnergy
    have he (x : T) : (R η x).val = U (η x).val := rfl
    simp only [he, U.inner_map_map]
  apply ext_of_observe
  intro S F
  let G : SpinConfiguration N → ℝ := fun σ => observe F (rotateConfig U σ)
  have hc : Continuous G := (observe F).continuous.comp (rotateConfig U).continuous
  rw [rotateLaw,ProbabilityMeasure.toMeasure_map,integral_map
    (rotateConfig U).measurable.aemeasurable (observe F).continuous.aestronglyMeasurable]
  change (∫ σ, G σ ∂(periodLaw p (torusLaw N β p)).toMeasure) =
    ∫ σ, observe F σ ∂(periodLaw p (torusLaw N β p)).toMeasure
  rw [integral_periodLaw p _ hc,integral_periodLaw p _ (observe F).continuous,
    integral_torusLaw, integral_torusLaw]
  have he := hr.integral_comp R.measurableEmbedding
    (fun η => observe F (extendPeriod p η) * torusWeight β p η)
  simp only [hw] at he
  exact congrArg (· / torusPartition N β p) he

theorem exists_dyadic_limit (N : ℕ+) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 β)) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun k => torusState N (t (φ k)) (dyadicProjection (φ k))) atTop (𝓝 ν) ∧
      IsTranslationInvariant ν ∧ IsGibbsState β ν ∧
      ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotateLaw U ν = ν := by
  obtain ⟨ν,φ,hφ,hu⟩ := CompactSpace.tendsto_subseq
    (fun k => torusState N (t k) (dyadicProjection k))
  obtain ⟨hs,hg⟩ := gibbs_of_torus_cluster ht eventually_injOn_dyadic
    (hu.mapClusterPt.of_comp hφ.tendsto_atTop)
  refine ⟨ν,φ,hφ,hu,hs,hg,fun U => ?_⟩
  have hc : Continuous (rotateLaw U) := ProbabilityMeasure.continuous_map
    (rotateConfig U).continuous
  exact tendsto_nhds_unique ((hc.tendsto _).comp hu)
    (hu.congr' (Eventually.of_forall fun _ => (rotate_torusState _ _ U).symm))

theorem exists_critical_periodic_limit (N : ℕ+) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun k => torusState N (criticalBeta N) (dyadicProjection (φ k))) atTop (𝓝 ν) ∧
      IsTranslationInvariant ν ∧ IsGibbsState (criticalBeta N) ν ∧
      ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotateLaw U ν = ν :=
  exists_dyadic_limit (β := criticalBeta N) N (t := fun _ => criticalBeta N) tendsto_const_nhds

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
