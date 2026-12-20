module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Upper
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.UpperCluster
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MarkLimit

/-! Upper comparison along any converging spin marginal.
The convergence requirements concern only one-site marks, as in
continuity/marginal.md, lines 38–59. See continuity/quenched.md (2)–(4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

def ConditionalLimit (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ W : Spin N → ℝ, Continuous W →
    Tendsto (fun a => ∫ σ, |conditional β (box a) W σ - boxMean a W σ|
      ∂μ.toMeasure) atTop (𝓝 0)

namespace Perturbation

variable (P : Perturbation N) {x b z : ℝ} {n : ℕ → ℕ}

def sampleError {T : Type} [AddCommGroup T] [Fintype T] (β x : ℝ) (π : Site →+ T) (a i : ℕ) (hs : Valid (rate i) P.c) : ℝ :=
  ∑ j, (P.sample β π (rate i) x j (P.logMark β (box a) (some j)) -
    P.c j * ∫ σ, P.logMark β (box a) (some j) σ
      ∂(P.state β π hs x).toMeasure)

theorem quotient_upper_local {T : Type} [AddCommGroup T] [Fintype T]
    {a i : ℕ} (β x : ℝ) {π : Site →+ T} (hs : Valid (rate i) P.c)
    (hi : Set.InjOn π (neighborhood (box a) : Set Site))
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ j v, |P.mark j v| ≤ B) :
    P.quotient β π (rate i) x ≤
      P.localValue β x (box a) (P.state β π hs x) +
      P.sampleError β x π a i hs + 2 * B * ((neighborhood (box a)).card ^ 2 : ℕ) *
        rate i * (∑ j, P.c j)^2 := by
  rw [P.localValue_apply,sampleError,Finset.sum_sub_distrib,add_assoc
    (∫ σ, P.linear x (σ 0) ∂(P.state β π hs x).toMeasure),
    add_sub_cancel]
  exact P.quotient_upper β hi x hs (rate_pos _) hB hm

theorem tendsto_sampleError (hc : ConditionalLimit β μ) (hβ : 0 < β)
    (hn : Tendsto n atTop atTop) (hs : ∀ i, Valid (rate (n i)) P.c)
    (hu : Tendsto (fun i => P.state β (dyadicProjection (outer (n i))) (hs i) x) atTop (𝓝 μ)) :
    Tendsto (fun p : ℕ × ℕ => P.sampleError β x (dyadicProjection (outer (n p.2))) p.1
      (n p.2) (hs p.2))
      (Filter.curry atTop atTop) (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun j _ => P.tendsto_sample_sub_mark hc hβ hn hs x j hu
  rw [Finset.sum_const_zero] at h
  exact h

private theorem eventually_lt_aux {f : ℕ → ℝ} {u v w : ℕ × ℕ → ℝ}
    (hu : Tendsto u (Filter.curry atTop atTop) (𝓝 z))
    (hv : Tendsto v (Filter.curry atTop atTop) (𝓝 0))
    (hw : Tendsto w (Filter.curry atTop atTop) (𝓝 0))
    (hi : ∀ a : ℕ, ∀ᶠ i in atTop, f i ≤ u (a,i) + v (a,i) + w (a,i))
    (hb : z < b) : ∀ᶠ i in atTop, f i < b := by
  have h := (hu.add hv).add hw
  rw [add_zero,add_zero] at h
  obtain ⟨a,ha⟩ := (eventually_curry_iff.mp (h.eventually (gt_mem_nhds hb))).exists
  exact (hi a).and ha |>.mono fun _ h => h.1.trans_lt h.2

private theorem tendsto_rate_cost (P : Perturbation N) (B : ℝ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun p : ℕ × ℕ => 2 * B * ((neighborhood (box p.1)).card ^ 2 : ℕ) *
      rate (n p.2) * (∑ j, P.c j)^2) (Filter.curry atTop atTop) (𝓝 0) := by
  refine Tendsto.curry (f := fun a i => 2 * B * ((neighborhood (box a)).card ^ 2 : ℕ) *
      rate (n i) * (∑ j, P.c j)^2) (Eventually.of_forall fun a => ?_)
  have hr := (tendsto_nhdsWithin_iff.mp tendsto_rate).1.comp hn
  simpa only [Function.comp_def,mul_zero,zero_mul] using
    (hr.const_mul (2 * B * ((neighborhood (box a)).card ^ 2 : ℕ))).mul_const ((∑ j, P.c j)^2)

private theorem eventually_lt_of_projections
    {T : ℕ → Type} [∀ i, AddCommGroup (T i)] [∀ i, Fintype (T i)]
    (π : ∀ i, Site →+ T i) (hi : ∀ S : Finset Site, ∀ᶠ i in atTop, Set.InjOn (π i) (S : Set Site))
    (hn : Tendsto n atTop atTop) (hs : ∀ i, Valid (rate (n i)) P.c)
    (hu : Tendsto (fun i => P.state β (π i) (hs i) x) atTop (𝓝 μ))
    (he : Tendsto (fun p : ℕ × ℕ => P.sampleError β x (π p.2) p.1 (n p.2) (hs p.2))
      (Filter.curry atTop atTop) (𝓝 0))
    (hv : Tendsto (fun a => P.localValue β x (box a) μ) atTop (𝓝 z)) (hb : z < b) :
    ∀ᶠ i in atTop, P.quotient β (π i) (rate (n i)) x < b := by
  obtain ⟨B,hB,_,hm⟩ := P.exists_bounds x
  have hl := tendsto_iterated (g := fun a => P.localValue β x (box a) μ)
    (l := (atTop : Filter ℕ)) (f := fun a i => P.localValue β x (box a)
      (P.state β (π i) (hs i) x))
      (fun a => ((P.continuous_localValue β x (box a)).tendsto μ).comp hu) hv
  refine eventually_lt_aux (f := fun i =>
      P.quotient β (π i) (rate (n i)) x) hl
    he
    (P.tendsto_rate_cost B hn) ?_ hb
  intro a
  filter_upwards [hi (neighborhood (box a))] with i hπ
  exact P.quotient_upper_local (a := a) (i := n i) β x (hs i) hπ hB hm

theorem eventually_quotient_lt (hc : ConditionalLimit β μ) (hβ : 0 < β)
    (hn : Tendsto n atTop atTop) (hs : ∀ i, Valid (rate (n i)) P.c)
    (hu : Tendsto (fun i => P.state β (dyadicProjection (outer (n i))) (hs i) x) atTop (𝓝 μ))
    (hv : Tendsto (fun a => P.localValue β x (box a) μ) atTop (𝓝 z)) (hb : z < b) :
    ∀ᶠ i in atTop, P.quotient β (dyadicProjection (outer (n i))) (rate (n i)) x < b := by
  have hl : Tendsto (fun i => outer (n i)) atTop atTop := tendsto_outer.comp hn
  have hpi (S : Finset Site) : ∀ᶠ i in atTop,
      Set.InjOn (dyadicProjection (outer (n i))) (S : Set Site) :=
    hl.eventually (eventually_injOn_dyadic S)
  exact P.eventually_lt_of_projections (T := fun i => DyadicTorus (outer (n i)))
    (β := β) (μ := μ) (n := n) (x := x)
    (fun i => dyadicProjection (outer (n i))) hpi hn hs hu
    (P.tendsto_sampleError (x := x) (n := n) hc hβ hn hs hu) hv hb

end Perturbation

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
