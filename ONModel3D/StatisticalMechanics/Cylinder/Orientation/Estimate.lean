module

public import ONModel3D.StatisticalMechanics.Cylinder.Orientation.Guard
public import ONModel3D.StatisticalMechanics.Cylinder.Orientation.Mean
import Mathlib.Tactic

/-! A single exceptional event covers both layers, with no restriction
on their separation. On this event the norm of the test suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation

open Filter MeasureTheory
open Mehler (Label)
open Reading (Full Pair)
open Direction (layerMean continuous_mean)
open Shape (Box widths)
open Observe (cap)
open Affinity (half)
open Temporal (record)
open scoped Topology BoundedContinuousFunction

variable {N L : ℕ+} {β ρ m δ ε : ℝ} {M : ℕ} [NeZero M] {S : Finset Label}

def exception (N L : ℕ+) (M : ℕ) [NeZero M] (r : ℕ) (m ε : ℝ) : Set (Box L M → Spin N) :=
  {σ | ε ≤ dist (means (Periodic.read (half L r) σ)) (center N m)}

theorem measurable_exception (N L : ℕ+) (M : ℕ) [NeZero M] (r : ℕ) (m ε : ℝ) :
    MeasurableSet (exception N L M r m ε) := by
  have ha : Continuous (means (N := N) (L := L)) :=
    (continuous_mean.comp continuous_fst).prodMk (continuous_mean.comp continuous_snd)
  exact measurableSet_le measurable_const
    (((ha.comp (Periodic.continuous_read N L (M*L.val) (half L r))).dist continuous_const).measurable)

theorem rare (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (M : ℕ) [NeZero M] (r : ℕ) (hδ : 0 < δ) (hd : δ < 1) (hε : 0 < ε) :
    Tendsto (fun L => (Bias.tilt N L β M
      (Shape.field L ρ (spontaneousMagnetization N β) (Excess.lower δ L))).real
      (exception N L M r (spontaneousMagnetization N β) ε)) widths (𝓝 0) := by
  have ht := (selected hN hβ hm hρ M hδ hd (fun _ => 0) hε).add
    (selected hN hβ hm hρ M hδ hd (fun L => half L r) hε)
  rw [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (.of_forall fun L =>
    (measureReal_mono ?_).trans (measureReal_union_le _ _)) ht
  intro σ hσ
  simp only [exception,Set.mem_ofPred_eq,Prod.dist_eq] at hσ
  simpa only [Set.mem_ofPred_eq,means,Periodic.read,center,axis,
    dist_eq_norm,le_max_iff,Set.mem_union,Nat.cast_zero] using hσ

private theorem integrable_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → ℝ} {B : ℝ} (hm : Measurable F) (hb : ∀ x, ‖F x‖ ≤ B) :
    Integrable F μ :=
  (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall hb)

theorem estimate (N : ℕ+) (hm : 0 < m) (A : ℝ) (r : ℕ)
    {S : Finset Label} (f : Full N S →ᵇ ℝ) (k : ℕ) :
    ∃ ε > (0:ℝ), ∀ (L : ℕ+) (M : ℕ) [NeZero M] (μ : Measure (Box L M → Spin N)) [IsProbabilityMeasure μ],
      dist (∫ σ, Gauge.test (fun p => f (Reading.Z S A p))
          (Periodic.read (half L r) σ) ∂μ)
        (∫ σ, test hm f (record S m A r σ) ∂μ) ≤
      (∫ σ, cap (add_nonneg (norm_nonneg f) (norm_nonneg f)) k (record S m A r σ) ∂μ) +
        μ.real (exception N L M r m ε) * (‖f‖ + ‖f‖) := by
  obtain ⟨ε,hε,h⟩ := close hm A f k
  refine ⟨ε,hε,?_⟩
  intro L M _ μ _
  have := Reading.borel_full N S
  let Y := fun p : Layer N L × Layer N L => f (Reading.Z S A p)
  let p := fun σ : Box L M → Spin N => Periodic.read (half L r) σ
  let X := fun σ : Box L M → Spin N => record S m A r σ
  let E := exception N L M r m ε
  let B := ‖f‖ + ‖f‖
  have hB : 0 ≤ B := add_nonneg (norm_nonneg f) (norm_nonneg f)
  have hp : Measurable p := (Periodic.continuous_read N L (M * L.val) _).measurable
  have hx : Measurable X := (Temporal.continuous_record N L S m A r M).measurable
  have hy : Measurable Y := f.continuous.measurable.comp (Reading.measurable_Z N L S A)
  have hb (σ) : ‖Gauge.test Y (p σ)‖ ≤ ‖f‖ :=
    Gauge.norm_test (norm_nonneg f) (fun _ => f.norm_coe_le_norm _) _
  have hg (σ) : ‖test hm f (X σ)‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  have hE : MeasurableSet E := measurable_exception ..
  have hg' : Integrable (fun σ => test hm f (X σ)) μ :=
    integrable_bound ((test hm f).continuous.measurable.comp hx) hg
  have hf' : Integrable (fun σ => Gauge.test Y (p σ)) μ :=
    integrable_bound ((Gauge.measurable_test hy).comp hp) hb
  have hc : Integrable (fun σ => cap hB k (X σ)) μ :=
    integrable_bound ((cap hB k).continuous.measurable.comp hx) (fun _ => Observe.cap_bound hB k _)
  have hi : Integrable (E.indicator (fun _ => B)) μ := (integrable_const _).indicator hE
  rw [dist_eq_norm,← integral_sub hf' hg']
  refine (norm_integral_le_of_norm_le (hc.fun_add hi) (.of_forall fun σ => ?_)).trans_eq ?_
  · by_cases he : σ ∈ E
    · rw [Set.indicator_of_mem he]
      have h₀ : 0 ≤ cap hB k (X σ) := le_min hB (by positivity)
      exact (norm_sub_le ..).trans ((add_le_add (hb σ) (hg σ)).trans
        (le_add_of_nonneg_left h₀))
    rw [Set.indicator_of_notMem he,add_zero]
    exact h L (p σ) (lt_of_not_ge he)
  · rw [integral_add hc hi,integral_indicator_const _ hE,smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation
end
