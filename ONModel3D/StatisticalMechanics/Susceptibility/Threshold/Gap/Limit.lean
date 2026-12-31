module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap.Definition

/-! The fixed coarse estimate gives a limiting channel. Its own
exponential factor can then be used for the sharp backward estimate.
Changing a finite initial segment preserves the entire limiting data,
including the filter on which the mixed pairing converges. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap

open Filter Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℕ → Row E} {s : Rate} {J : ℕ → ℕ} {test : ℕ → E → Prop}
    {u : Run R s J test}

theorem Stable.no_limit (hu : Stable u) {b q : ℝ} (hq : 1 < q)
    (p : Channel b q) {w : ℕ → p.F} (hb : 0 < b)
    (hr : Ratios R u.i u.k b) {loss : ℕ} {l : Filter ℕ}
    (h : Matches R u.i u.k u.W p w loss l) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu q hq)
  let v : ℕ → ℕ := fun n => max N n
  have he : v =ᶠ[atTop] id :=
    (eventually_ge_atTop N).mono fun _ hn => max_eq_right hn
  have ht : Tendsto v atTop atTop := tendsto_id.congr' he.symm
  have hl : v =ᶠ[l] id := he.filter_mono h.late
  have hv : Tendsto v l l := tendsto_id.congr' hl.symm
  let z : Run R (rate s q hq) J test := {
    i := u.i ∘ v
    k := u.k ∘ v
    V := u.V ∘ v
    late := u.late.comp ht
    far := u.far.comp ht
    levels := fun n => u.levels (v n)
    history := fun n => u.history (v n)
    good := fun n => u.good (v n)
    norm := fun n => u.norm (v n)
    record := fun n => (hN (v n) (le_max_left ..)).1
    large := fun n => (hN (v n) (le_max_left ..)).2 }
  refine z.no_limit p (w := w) hb (fun m => (hr m).comp ht) (loss := loss) (l := l)
    ⟨h.active,h.late,h.compatible,h.norm.comp hv,?_,h.pairing.comp hv⟩
  intro m c hc
  refine h.bound m c ?_
  filter_upwards [hl,hc] with n hn hn'
  change ‖(R (u.i (v n))).P (u.k (v n)-(m+loss)) (u.W (v n))‖ ≤ c at hn'
  rwa [hn] at hn'

theorem Stable.exclude (hu : Stable u) (hr : Reference R s J)
    (hc : Extracts R s J test) : False := by
  obtain ⟨a,b,ha,hb,hb',ht⟩ := hr u.i u.k u.late u.far fun n => (u.levels n).2
  let v := u.restrict a ha
  obtain ⟨f,q,p,w,loss,l,hf,hq,hw⟩ := hc v.i v.k v.V v.W b v.late v.far
    v.levels v.good v.controlled (fun n => (v.unit n).1) hb hb' ht
  exact ((hu.restrict a ha).restrict f hf).no_limit hq p hb
    (fun m => (ht m).comp hf.tendsto_atTop) hw

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap
