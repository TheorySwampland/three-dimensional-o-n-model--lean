module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Decision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction

/-! For the two-source preparation, singularity in the magnetic field
is equivalent to recovering one specific bounded statistic of the true
wall in mean absolute error under the two original laws together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open Critical Filter MeasureTheory Uniqueness
open NonGaussian (betaChi)
open Restriction (joint vector)
open Window (normalized)
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q M : FieldLaw 2} {ι : Type*} {l : Filter ι}
  {j : ι → ℕ} {P : ι → Pair} {t d A : ℝ}

namespace Decision

variable (F : Decision (Annulus t)) (h : Realizes ν S p u Q)

def test : Field 2 →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun ω => F.read (Annulus.read t ω))
    (F.continuous.comp (continuous_pi fun _ => continuous_eval_const _)) 1
    (fun _ => (Real.norm_of_nonneg (F.bound _).1).trans_le (F.bound _).2)

def lattice (n : ℕ) (σ : SpinConfiguration 2) := F.test (normalized h n σ)

theorem continuous_lattice (hS : IsRawField S) (n : ℕ) :
    Continuous (F.lattice h n) :=
  F.test.continuous.comp ((lattice_scaled hS (probeUnit ν S p)).continuous _)

theorem lattice_bound (n : ℕ) (σ : SpinConfiguration 2) :
    F.lattice h n σ ∈ Set.Icc (0:ℝ) 1 := F.bound _

theorem clipped (hS : IsRawField S) (n : ℕ) (σ : SpinConfiguration 2) :
    F.test (vector h t n σ) = F.lattice h n σ :=
  congrArg F.read (funext fun g => Restriction.vector_eq h t n hS σ g)

theorem plain (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop) :
    Tendsto (fun i => ∫ σ, F.lattice h (j i) σ ∂vacuum) l
      (𝓝 (∫ x, F.read x ∂Q.toMeasure.map (Annulus.read t))) := by
  rw [integral_map (Annulus.read_measurable _).aemeasurable F.measurable.aestronglyMeasurable]
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (h.limit.1.comp hj) F.test
  refine ht.congr fun i => ?_
  change (∫ ω, F.test ω ∂(law ν S (probeUnit ν S p) (Window.mesh h (j i))).toMeasure) = _
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    ((lattice_scaled hS (probeUnit ν S p)) _).1.aemeasurable
    F.test.continuous.aestronglyMeasurable]
  exact congrArg (fun R : ProbabilityMeasure (SpinConfiguration 2) =>
    ∫ σ, F.lattice h (j i) σ ∂R.toMeasure)
      (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)

theorem charged (hS : IsRawField S)
    (hm : Tendsto (fun i => joint h t (j i) (P i)) l (𝓝 M.toFiniteMeasure)) :
    Tendsto (fun i => ∫ σ, 1 - F.lattice h (j i) σ ∂(fieldMeasure (P i)).toMeasure) l
      (𝓝 (∫ x, 1 - F.read x ∂M.toMeasure.map (Annulus.read t))) := by
  rw [integral_map (f := fun x => 1 - F.read x) (Annulus.read_measurable _).aemeasurable
    (measurable_const.sub F.measurable).aestronglyMeasurable]
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hm (1-F.test)
  refine ht.congr fun i => ?_
  change (∫ ω, (1-F.test) ω ∂(fieldMeasure (P i)).toMeasure.map (vector h t (j i))) = _
  rw [integral_map (Restriction.vector_continuous ..).measurable.aemeasurable
    (1-F.test).continuous.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun σ => congrArg ((1:ℝ) - ·) (F.clipped h hS _ σ))

def scoreError (P : Pair) (n : ℕ) :=
  (∫ σ, F.lattice h n σ ∂vacuum) + ∫ σ, 1 - F.lattice h n σ ∂(fieldMeasure P).toMeasure

theorem score_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) (hm : Tendsto (fun i => joint h t (j i) (P i)) l
      (𝓝 M.toFiniteMeasure)) :
    Tendsto (fun i => F.scoreError h (P i) (j i)) l
      (𝓝 (F.cost (Q.toMeasure.map (Annulus.read t)) (M.toMeasure.map (Annulus.read t)))) :=
  (F.plain h hν hS hj).add (F.charged h hS hm)

def error (q : Pair) (n : ℕ) :=
  ∫ σ, |F.lattice h n σ - gate ⌊t * u n⌋₊ q σ| ∂(vacuum + (fieldMeasure q).toMeasure)

private theorem compare {μ : Measure (SpinConfiguration 2)} {X Y : SpinConfiguration 2 → ℝ}
    (hx : Integrable X μ) (hy : Integrable Y μ)
    (hx₀ : ∀ σ, 0 ≤ X σ) (hy₀ : ∀ σ, 0 ≤ Y σ) :
    dist (∫ σ, X σ ∂μ) (∫ σ, |X σ - Y σ| ∂μ) ≤ ∫ σ, Y σ ∂μ := by
  rw [Real.dist_eq, ← integral_sub hx (hx.sub' hy).abs, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hy (.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs]
  have he := abs_abs_sub_abs_le_abs_sub (X σ) (X σ - Y σ)
  rw [abs_of_nonneg (hx₀ σ),sub_sub_cancel,abs_of_nonneg (hy₀ σ)] at he
  exact he

theorem error_le (hS : IsRawField S) (q : Pair) (n : ℕ) :
    dist (F.scoreError h q n) (F.error h q n) ≤
      (∫ σ, gate ⌊t * u n⌋₊ q σ ∂vacuum) +
      ∫ σ, 1 - gate ⌊t * u n⌋₊ q σ ∂(fieldMeasure q).toMeasure := by
  let r := ⌊t * u n⌋₊
  have hi (μ : Measure (SpinConfiguration 2)) [IsFiniteMeasure μ] :
      Integrable (F.lattice h n) μ :=
    (F.continuous_lattice h hS n).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg (μ : Measure (SpinConfiguration 2)) [IsFiniteMeasure μ] :
      Integrable (gate r q) μ :=
    (gate r q).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let ρ := (fieldMeasure q).toMeasure
  rw [scoreError,error, integral_add_measure ((hi vacuum).sub' (hg vacuum)).abs
    ((hi ρ).sub' (hg ρ)).abs]
  refine (dist_add_add_le ..).trans (add_le_add
    (compare (hi _) (hg _) (fun σ => (F.lattice_bound h n σ).1) (gate_pos _ _)) ?_)
  have he := compare ((integrable_const (1:ℝ)).sub' (hi ρ))
    ((integrable_const (1:ℝ)).sub' (hg ρ))
    (fun σ => sub_nonneg.mpr (F.lattice_bound h n σ).2)
    (fun σ => sub_nonneg.mpr (gate_le r q σ))
  have hid (x y : ℝ) : |1 - x - (1 - y)| = |x - y| := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
  simpa only [hid] using he

theorem error_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) (hw : Current.BoundedTwist) (hb : SourceBounds l (u ∘ j) P d A)
    (hd : 0 < d) (ht : 0 < t)
    (hm : Tendsto (fun i => joint h t (j i) (P i)) l (𝓝 M.toFiniteMeasure)) :
    Tendsto (fun i => F.error h (P i) (j i)) l
      (𝓝 (F.cost (Q.toMeasure.map (Annulus.read t)) (M.toMeasure.map (Annulus.read t)))) := by
  refine (F.score_limit h hν hS hj hm).congr_dist ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (gate_limit hb hw hd (h.strict.tendsto_atTop.comp hj) ht)
    (fun _ => dist_nonneg) (fun i => F.error_le h hS (P i) (j i))

end Decision

/-- At each prescribed accuracy a single continuous reading of finitely many
fixed magnetic windows recovers the near-source prediction on the true wall.
Both laws in the error integral are original lattice laws. -/
def Visible (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (P : ι → Pair) (t : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ F : Decision (Annulus t), ∀ᶠ i in l, F.error h (P i) (j i) < ε

theorem visible_iff [l.NeBot] (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (hw : Current.BoundedTwist)
    (hb : SourceBounds l (u ∘ j) P d A) (hd : 0 < d) (ht : 0 < t)
    (hm : Tendsto (fun i => joint h t (j i) (P i)) l (𝓝 M.toFiniteMeasure)) :
    Visible h l j P t ↔
    (Q.toMeasure.map (Annulus.read t)).MutuallySingular (M.toMeasure.map (Annulus.read t)) := by
  rw [Decision.singular_iff]
  constructor
  · intro hv ε hε
    obtain ⟨F,hF⟩ := hv _ (half_pos hε)
    exact ⟨F,(le_of_tendsto (F.error_limit h hν hS hj hw hb hd ht hm)
      (hF.mono fun _ hi => hi.le)).trans_lt (half_lt_self hε)⟩
  · intro hs ε hε
    obtain ⟨F,hF⟩ := hs _ hε
    exact ⟨F,(F.error_limit h hν hS hj hw hb hd ht hm).eventually_lt_const hF⟩

section Trial

variable {κ : Type} {m : Filter κ} {i : κ → ℕ} {f : κ → Pair}
  {hS : IsRawField S} {α D C : ℝ} {k : ℕ}

/-- The reconstruction test can be checked on any one ultrafilter.
No convergence or singularity of any charged field is assumed. -/
theorem wall_of_visible (h : Realizes ν S p u Q) (hr : Bond.Recovers ν hS p)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hi : Tendsto i m atTop) (hw : Current.BoundedTwist) (hb : SourceBounds m (u ∘ i) f d A)
    (hm : Tendsto (fun z => ∫ σ, (f z).source σ ∂vacuum) m (𝓝 1))
    (hd : 0 < d) (he : ∀ᶠ z in m, Exclusion.Detection.Mixing.error (f z) ≤ 1/8)
    (hα : d < α) (hg : Exclusion.Detection.Decay m (u ∘ i) f α d D)
    (hC : 0 < C) (hflow : Dose.Transport.Flow ν k C) (hu : d ≤ 3)
    (U : Ultrafilter κ) (hU : (U : Filter κ) ≤ m)
    (hv : ∀ t > (0 : ℝ), Visible h (U : Filter κ) i f t) :
    WallTest (Unit.T ν) u d := by
  have ha : SourceBounds (U : Filter κ) (u ∘ i) f d A :=
    ⟨hb.positive,fun r s hs hr => (hb.test r s hs hr).filter_mono hU⟩
  have hm' := Restriction.marks h hν hS hp hi hw hb hm hd he hα hg U hU
    (fun t ht _ hM => (visible_iff h hν hS (hi.mono_left hU) hw ha hd ht hM).mp (hv t ht))
  exact hm'.wall hr hν hp hw hC hflow h.strict.tendsto_atTop (hi.mono_left hU) hu

/-- Consequently, failure of the trial forces a fixed error on some
physical annulus, even after any further choice of ultrafilter. -/
theorem error_of_failure (h : Realizes ν S p u Q) (hr : Bond.Recovers ν hS p)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hi : Tendsto i m atTop) (hw : Current.BoundedTwist) (hb : SourceBounds m (u ∘ i) f d A)
    (hm : Tendsto (fun z => ∫ σ, (f z).source σ ∂vacuum) m (𝓝 1))
    (hd : 0 < d) (he : ∀ᶠ z in m, Exclusion.Detection.Mixing.error (f z) ≤ 1/8)
    (hα : d < α) (hg : Exclusion.Detection.Decay m (u ∘ i) f α d D)
    (hC : 0 < C) (hflow : Dose.Transport.Flow ν k C) (hu : d ≤ 3)
    (hn : ¬ WallTest (Unit.T ν) u d) (U : Ultrafilter κ) (hU : (U : Filter κ) ≤ m) :
    ∃ t > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ F : Decision (Annulus t),
      ∀ᶠ z in (U : Filter κ), ε ≤ F.error h (f z) (i z) := by
  by_contra hn'
  apply hn
  refine wall_of_visible h hr hν hp hi hw hb hm hd he hα hg hC hflow hu U hU ?_
  intro t ht ε hε
  by_contra hF
  apply hn'
  refine ⟨t,ht,ε,hε,fun F => ?_⟩
  have hx : ¬ ∀ᶠ z in (U : Filter κ), F.error h (f z) (i z) < ε :=
    fun hz => hF ⟨F,hz⟩
  exact (not_eventually.mp hx).eventually.mono fun _ hz => le_of_not_gt hz

end Trial
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
