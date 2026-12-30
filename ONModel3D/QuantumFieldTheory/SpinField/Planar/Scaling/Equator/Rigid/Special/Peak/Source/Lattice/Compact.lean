module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Moving
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity

/-! A moving lattice limit is locally uniform on a compact chart.
Measurable step functions can be integrated along the ultrafilter
without applying countable convergence to that filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

variable {X : Type*} [MetricSpace X] {K : Set X} {u : Ultrafilter ℕ}
    {f : ℕ → X → ℝ} {g : X → ℝ}

def Varying (u : Ultrafilter ℕ) (K : Set X) (f : ℕ → X → ℝ) (g : X → ℝ) : Prop :=
  ∀ x ∈ K, ∀ y : ℕ → X, Tendsto y u (𝓝[K] x) → Tendsto (fun i => f i (y i)) u (𝓝 (g x))

namespace Varying

variable (h : Varying u K f g) (hu : (u : Filter ℕ) ≤ atTop)

include h hu

theorem around {ε : ℝ} (he : 0 < ε) {x : X} (hx : x ∈ K) :
    ∃ δ > 0, ∀ᶠ i in u, ∀ y ∈ K, dist y x < δ → dist (f i y) (g x) < ε := by
  classical
  by_contra hn
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let bad (i n : ℕ) := ∃ y ∈ K, dist y x < r n ∧ ε ≤ dist (f i y) (g x)
  have hb (n : ℕ) : ∀ᶠ i in u, bad i n := by
    have hh : ¬∀ᶠ i in u, ∀ y ∈ K, dist y x < r n → dist (f i y) (g x) < ε :=
      fun h' => hn ⟨_, hr n, h'⟩
    filter_upwards [(not_eventually.mp hh).eventually] with i hi
    push Not at hi
    exact hi
  let k (i : ℕ) := Nat.findGreatest (bad i) i
  have hk : Tendsto k u atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [(eventually_ge_atTop n).filter_mono hu, hb n] with i hi hj
    exact Nat.le_findGreatest hi hj
  let y i := if h' : bad i (k i) then h'.choose else x
  have hy : ∀ᶠ i in u, y i ∈ K ∧ dist (y i) x < r (k i) ∧ ε ≤ dist (f i (y i)) (g x) := by
    filter_upwards [hb 0] with i hi
    have hh : bad i (k i) := Nat.findGreatest_spec (Nat.zero_le i) hi
    rw [show y i = hh.choose from dite_eq_left hh]
    exact hh.choose_spec
  have hl : Tendsto y u (𝓝[K] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun δ hd => ?_,
      hy.mono fun _ hi => hi.1⟩
    filter_upwards [hy, (ht.comp hk).eventually_lt_const hd] with i hi hi'
    exact hi.2.1.trans hi'
  obtain ⟨i, hi, hi'⟩ := (hy.and (Metric.tendsto_nhds.mp (h x hx y hl) _ he)).exists
  exact hi.2.2.not_gt hi'

theorem continuous : ContinuousOn g K := by
  refine Metric.continuousOn_iff.mpr fun x hx ε he => ?_
  obtain ⟨δ, hd, hv⟩ := h.around hu (half_pos he) hx
  refine ⟨δ, hd, fun y hy hy' => ?_⟩
  have hm : Tendsto (fun _ : ℕ => y) u (𝓝[K] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, .of_forall fun _ => hy⟩
  exact (le_of_tendsto ((h y hy _ hm).dist tendsto_const_nhds)
    (hv.mono fun _ hh => (hh y hy hy').le)).trans_lt (half_lt_self he)

theorem uniform (hk : IsCompact K) : TendstoUniformlyOn f g u K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε he x hx => ?_
  obtain ⟨δ, hd, hv⟩ := h.around hu (half_pos he) hx
  obtain ⟨r, hr, hw⟩ := Metric.continuousOn_iff.mp (h.continuous hu) x hx _ (half_pos he)
  refine ⟨K ∩ Metric.ball x (min δ r), inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (lt_min hd hr))), ?_⟩
  filter_upwards [hv] with i hi y hy
  obtain ⟨hy₁, hy₂⟩ := lt_min_iff.mp (show dist y x < min δ r from hy.2)
  exact (dist_triangle _ (g x) _).trans_lt ((add_lt_add (hw y hy.1 hy₂)
    ((dist_comm _ _).trans_lt (hi y hy.1 hy₁))).trans_eq (add_halves ε))

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]

theorem integral (hk : IsCompact K)
    (hm : ∀ᶠ i in u, AEStronglyMeasurable (f i) (μ.restrict K)) :
    Tendsto (fun i => ∫ x in K, f i x ∂μ) u (𝓝 (∫ x in K, g x ∂μ)) := by
  have hg := (h.continuous hu).integrableOn_compact (μ := μ) hk
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε / (μ.real K + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ * μ.real K < ε :=
    (mul_lt_mul_of_pos_left (lt_add_one _) hd).trans_eq (div_mul_cancel₀ _ (by positivity))
  filter_upwards [hm, Metric.tendstoUniformlyOn_iff.mp (h.uniform hu hk) _ hd] with i hi hq
  have he' (x : X) (hx : x ∈ K) : ‖f i x - g x‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]
    exact (hq x hx).le
  have ht : IntegrableOn (fun x => f i x - g x) K μ :=
    (integrableOn_const hk.measure_lt_top.ne (C := δ)).mono'
      (hi.sub hg.aestronglyMeasurable) ((ae_restrict_mem hk.measurableSet).mono he')
  have hf : IntegrableOn (f i) K μ :=
    (ht.add hg).congr (.of_forall fun x => sub_add_cancel (f i x) (g x))
  rw [dist_eq_norm, ← integral_sub hf hg]
  exact (norm_setIntegral_le_of_norm_le_const hk.measure_lt_top he').trans_lt hδ

end Varying


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
