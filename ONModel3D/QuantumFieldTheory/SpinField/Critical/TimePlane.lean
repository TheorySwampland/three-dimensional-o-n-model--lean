module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Periodic

/-! Reflect across time zero on finite tori and pass to a single
infinite-volume law before taking a continuum limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeTimeReflection)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem project_reflection (k : ℕ) (x : Site) :
    dyadicProjection k (latticeTimeReflection x) =
      (axisMirror k 0).flip (dyadicProjection k x) := by
  funext i
  change _ = axisFlip k 0 (dyadicProjection k x) i
  rw [axisFlip_apply]
  by_cases hi : i = 0 <;> simp [dyadicProjection, latticeTimeReflection, hi]

theorem project_positive_time {r k : ℕ} (hk : r < 2^(k+1))
    {x : Site} (hx : x ∈ box r) (ht : 0 < x 0) :
    dyadicProjection k x ∈ (axisMirror k 0).side := by
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)
  have hn : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k+1)
  have he : (dyadicProjection k x 0).val = (x 0).toNat := by
    change (↑(x 0) : ZMod (2^(k+2))).val = _
    rw [← Int.toNat_of_nonneg ht.le, Int.cast_natCast,
      ZMod.val_natCast_of_lt (by omega)]
    simp [max_eq_left ht.le]
  change 0 < (dyadicProjection k x 0).val ∧ (dyadicProjection k x 0).val < _
  rw [he]
  omega

theorem torus_time_nonneg (β : ℝ) {r k : ℕ} (hk : r < 2^(k+1))
    (A : SpinConfiguration N → ℝ) (hc : Continuous A) (hr : ReadsPositiveTime r A) :
    0 ≤ ∫ σ, A (σ ∘ latticeTimeReflection) * A σ
      ∂(torusState N β (dyadicProjection k)).toMeasure := by
  let p := dyadicProjection k
  let m := axisMirror k 0
  have ha : m.ReadsHalf (A ∘ extendPeriod p) := by
    intro η ζ he
    apply hr
    intro x hx ht
    exact he (p x) (m.disjoint _ (project_positive_time hk hx ht))
  have he (η : PeriodicConfig N (DyadicTorus k)) :
      extendPeriod p η ∘ latticeTimeReflection = extendPeriod p (η ∘ m.flip) :=
    funext fun x => congrArg η (project_reflection k x)
  have hg : Continuous fun σ => A (σ ∘ latticeTimeReflection) * A σ :=
    (hc.comp (continuous_reflectConfig N)).mul hc
  rw [torusState, integral_periodLaw p _ hg]
  simp only [he]
  exact m.integral_torusLaw_nonneg p β (axis_splits k 0 N) ha
    (hc.comp (continuous_extendPeriod N p))

/-- A fixed finite reading fits in one open half for all sufficiently
large tori. The inverse temperatures need not be kept fixed. -/
theorem timeReflection_of_dyadic {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {t : ℕ → ℝ}
    (hu : Tendsto (fun k => torusState N (t k) (dyadicProjection (φ k))) atTop (𝓝 ν)) :
    HasTimeReflection ν := by
  intro r A hc hr
  let G : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => A (σ ∘ latticeTimeReflection) * A σ,
      (hc.comp (continuous_reflectConfig N)).mul hc⟩
  apply ge_of_tendsto (((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto ν).comp hu)
  filter_upwards [hφ.eventually (eventually_ge_atTop r)] with k hk
  exact torus_time_nonneg (t k) (k := φ k)
    (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self) A hc hr

theorem exists_reflection_state (N : ℕ+) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N),
      IsTranslationInvariant ν ∧ IsGibbsState (criticalBeta N) ν ∧
      (∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
        MeasurePreserving (rotate U) ν.toMeasure ν.toMeasure) ∧
      HasPositiveSpinMoments ν ∧ HasCubicSymmetry ν ∧ HasTimeReflection ν := by
  obtain ⟨ν,φ,hφ,hu,hs,hg,hr,hp⟩ := exists_positive_periodic_limit N
  exact ⟨ν,hs,hg,hr,hp,cubic_of_tendsto hu
    (Eventually.of_forall fun _ => cubic_torus N _ _),
    timeReflection_of_dyadic hφ.tendsto_atTop (t := fun _ => criticalBeta N) hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
