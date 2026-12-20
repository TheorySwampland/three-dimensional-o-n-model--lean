module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WholePlane

/-! Site reflections with a homogeneous field, continuity/periodic.md,
lines 40–56. The field contributes one half of its exponent at each
fixed site to each side. The diagonal argument uses the two-sheeted
quotient with its two pointwise fixed layers. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open MeasureTheory Filter
open QuantumFieldTheory.SpinField.Critical
open Activation (total continuous_total fieldLaw integral_fieldLaw fieldFactor_pos fieldState)
open QFTInfra.LatticeMaximalCorrelation (axisReflection diagonalReflection)
open scoped Topology

variable {N : ℕ+} {T : Type} [Fintype T] {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem splits_total (m : Mirror T) (e : Fin N) : m.Splits (total (T := T) e) := by
  have hs (x : T) : m.SameHalf x x := by
    by_cases hx : x ∈ m.side
    · exact .inl ⟨m.disjoint x hx,m.disjoint x hx⟩
    · exact .inr ⟨hx,hx⟩
  refine m.splits_of_bonds id id hs (fun _ s _ => s.val e) (fun _ => rfl) ?_
  intro ω
  exact Equiv.sum_comp (m.twice.toPerm m.flip) (fun t => (ω t).val e)

variable [AddCommGroup T]

theorem integral_fieldLaw_nonneg (m : Mirror T) (q : Site →+ T) (β : ℝ) (e : Fin N) (h : ℝ)
    (hs : m.Splits (torusEnergy (N := N) q)) {A : PeriodicConfig N T → ℝ}
    (ha : m.ReadsHalf A) (hc : Continuous A) :
    0 ≤ ∫ η, A (η ∘ m.flip) * A η ∂(fieldLaw β q e h).toMeasure := by
  let H (ω : PeriodicConfig N T) := h * total e ω + β * torusEnergy q ω
  have hH : Continuous H :=
    ((continuous_total e T).const_mul h).add ((continuous_torusEnergy N q).const_mul β)
  have hsplit : m.Splits H := by
    intro σ η ζ
    unfold H
    rw [mul_add,mul_left_comm (2 : ℝ) h,mul_left_comm (2 : ℝ) β,
      splits_total m e σ η ζ,hs σ η ζ,mul_add,mul_add,add_add_add_comm]
  rw [integral_fieldLaw,integral_torusLaw]
  refine div_nonneg (div_nonneg ?_ (torusPartition_pos N β q).le) (fieldFactor_pos β q e h).le
  simpa only [H,one_mul,Real.exp_add,torusWeight,mul_assoc] using
    m.integral_nonneg 1 hsplit hH ha hc

theorem fieldState_nonneg (m : Mirror T) (q : Site →+ T) (β : ℝ) (e : Fin N) (h : ℝ)
    {θ : Site → Site} (hs : m.Splits (torusEnergy (N := N) q))
    (he : ∀ x, q (θ x) = m.flip (q x)) {A : Set Site}
    (ha : ∀ x ∈ A, m.flip (q x) ∉ m.side)
    (F : SpinConfiguration N → ℝ) (hc : Continuous F) (hd : DependsOn F A) :
    0 ≤ ∫ σ, F σ * F (σ ∘ θ) ∂(fieldState β q e h).toMeasure := by
  have hr : Continuous fun σ : SpinConfiguration N => σ ∘ θ :=
    continuous_pi fun x => continuous_apply (θ x)
  have hf : m.ReadsHalf (F ∘ extendPeriod q) :=
    fun _ _ hg => hd (fun x hx => hg (q x) (ha x hx))
  have heq (η : PeriodicConfig N T) :
      F (extendPeriod q η) * F (extendPeriod q η ∘ θ) =
      F (extendPeriod q (η ∘ m.flip)) * F (extendPeriod q η) := by
    rw [mul_comm,show extendPeriod q η ∘ θ = extendPeriod q (η ∘ m.flip) from
      funext fun x => congrArg η (he x)]
  rw [fieldState,integral_periodLaw q _ (F := fun σ => F σ * F (σ ∘ θ)) (hc.mul (hc.comp hr))]
  simp only [heq]
  exact integral_fieldLaw_nonneg m q β e h hs hf (hc.comp (continuous_extendPeriod N q))

variable {β : ℝ} {e : Fin N} {φ : ℕ → ℕ} {h : ℕ → ℝ}

theorem wholePlane_of_dyadic (hφ : Tendsto φ atTop atTop)
    (hu : Tendsto (fun k => fieldState β (dyadicProjection (φ k)) e (h k)) atTop (𝓝 ν))
    (i : Fin 3) : ContinuousReflection ν {x | 0 ≤ x i} (axisReflection i 0) := by
  apply continuousReflection_of_tendsto hu
  intro A hA hH F hc hd
  have hh : ∀ᶠ k : ℕ in atTop, ∀ x ∈ A, (axisMirror k i).flip (dyadicProjection k x) ∉
      (axisMirror k i).side := by
    apply (eventually_all_finite hA).mpr
    intro x hx
    filter_upwards [eventually_height_lt (x := x i) (hH hx)] with k hk
    exact mt (axisFlip_mem k i (dyadicProjection k x)).mp (not_lt_of_ge hk.le)
  filter_upwards [hφ.eventually hh] with k hk
  exact fieldState_nonneg (axisMirror (φ k) i) (dyadicProjection (φ k)) β e (h k)
    (axis_splits (φ k) i N) (project_axis (φ k) i) hk F hc hd

theorem diagonal_of_skew (i j : Fin 3) (ε : ℤ) (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1)
    (hφ : Tendsto φ atTop atTop)
    (hu : Tendsto (fun d => fieldState β (skewProjection (φ d) i j ε) e (h d)) atTop (𝓝 ν)) :
    ContinuousReflection ν {x | 0 ≤ x i + ε * x j} (diagonalReflection i j ε 0) := by
  apply continuousReflection_of_tendsto hu
  intro A hA hH F hc hd
  have hh : ∀ᶠ k : ℕ in atTop, ∀ x ∈ A, (skewMirror k i j).flip (skewProjection k i j ε x) ∉
      (skewMirror k i j).side := by
    apply (eventually_all_finite hA).mpr
    intro x hx
    have hsucc : Tendsto (fun k : ℕ => k+1) atTop atTop := tendsto_add_atTop_nat 1
    filter_upwards [hsucc.eventually (eventually_height_lt (x := x i + ε * x j) (hH hx))]
      with k hk
    exact mt (skewFlip_mem k i j (skewProjection k i j ε x)).mp (not_lt_of_ge hk.le)
  filter_upwards [hφ.eventually hh] with d hd'
  exact fieldState_nonneg (skewMirror (φ d) i j) (skewProjection (φ d) i j ε) β e (h d)
    (skew_splits (φ d) i j ε hij hε N) (project_diagonal (φ d) i j ε hij hε) hd' F hc hd

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
