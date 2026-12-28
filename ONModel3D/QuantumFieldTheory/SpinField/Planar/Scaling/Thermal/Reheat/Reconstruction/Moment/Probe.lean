module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Reading

/-! Finite prefixes of the physical dyadic observations detect the
signed radial condition. A later observation in the same row is
used in place of the unknown leading coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment

open Critical Filter MeasureTheory NonGaussian
open Infrared (Dipole)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P Y : FieldLaw 2}
    {η c C Δ e α D : ℝ} {H A : Dipole}

def check (S : LatticeFamily) (H A : Dipole) (Δ e α D c : ℝ)
    (m J N l : ℕ) (β : ℝ) (a : Spacing) : Prop :=
  let R := observe S H A Δ e β a
  Pass R (R l) α D c (tolerance m) J N

def Probe (S : LatticeFamily) (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (P Y : FieldLaw 2) (H A : Dipole) (Δ e α D : ℝ) : Prop :=
  ∃ d > (0:ℝ), ∀ k : ℕ, ∃ J, ∃ᶠ N in atTop, ∃ l ≥ N,
    RowTest T q u hu P (profile P) Y (check S H A Δ e α D d k J N l)

theorem Test.samples (h : Test Y H A Δ e α D) (hα : 0 < α) :
    ∃ d > (0:ℝ), ∀ m, ∃ J, ∀ N, ∃ l ≥ N,
      Pass (score Y H A Δ e) (score Y H A Δ e l) α D d (tolerance m) J N := by
  let R := score Y H A Δ e
  let t := leading Y H A Δ e
  have ht : Tendsto R atTop (𝓝 t) := leading_limit (radial_iff.mp h.2) hα
  have hu : Regular (fit R α t) D := by
    unfold R
    rw [fit_score]
    exact h.2
  refine ⟨t/2,half_pos h.1,fun m => ?_⟩
  have hm := tolerance_pos m
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu.2 _ hm)
  refine ⟨J,fun N => ?_⟩
  have hp : Pass R t α D (t/2) (tolerance m) J N := by
    refine ⟨half_lt_self h.1,(hu.1 N).trans_lt (lt_add_of_pos_right _ hm),fun k hk => ?_⟩
    simpa only [Real.dist_eq,sub_zero] using hJ k (Finset.mem_Icc.mp hk).1
  exact ((eventually_ge_atTop N).and (hp.eventually (Q := fun _ => R)
    (fun _ => tendsto_const_nhds) ht)).exists

theorem probe_iff (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c)
    (hY : Y ∈ Infrared.cluster P (profile P)) (hα : 0 < α) :
    Probe S T q u h.pos P Y H A Δ e α D ↔ Test Y H A Δ e α D := by
  constructor
  · intro hv
    have hs : Supply (score Y H A Δ e) α D := by
      obtain ⟨d,hd,hm⟩ := hv
      refine ⟨d,hd,fun k => ?_⟩
      obtain ⟨J,hJ⟩ := hm k
      refine ⟨J,hJ.mono ?_⟩
      rintro N ⟨l,hN,hf⟩
      obtain ⟨b,a,z,hr,hh⟩ := hf.realization hS h hT hq hz hl ho hg hc
      exact ⟨l,hN,weak_of_frequently (Q := fun i => observe S H A Δ e (b i) (a i))
        (observe_limit hr hS H A Δ e) (observe_limit hr hS H A Δ e l) hh⟩
    have hy := hs.regular hα
    rw [fit_score] at hy
    exact hy
  · intro hv
    obtain ⟨d,hd,hm⟩ := hv.samples hα
    obtain ⟨t, ht, hy⟩ := ho.realize hY
    refine ⟨d,hd,fun k => ?_⟩
    obtain ⟨J,hJ⟩ := hm k
    refine ⟨J,Eventually.frequently (Eventually.of_forall fun N => ?_)⟩
    obtain ⟨l,hN,hp⟩ := hJ N
    let F := check S H A Δ e α D d k J N l
    have hh (b : ℕ → Length.Band) (a z : ℕ → Spacing) (hr : Realization S b a z Y) :
        ∀ᶠ i in atTop, F (b i) (a i) :=
      hp.eventually (Q := fun i => observe S H A Δ e (b i) (a i))
        (observe_limit hr hS H A Δ e) (observe_limit hr hS H A Δ e l)
    have hw := ho.eventual_rows hS h hT hq hz hl hg hc (Y := Y) (A := F)
      hh (s := Real.exp ∘ t) (fun _ => Real.exp_pos _) (Real.tendsto_exp_atTop.comp ht) hy.1
    exact ⟨l,hN,Real.exp ∘ t,fun _ => Real.exp_pos _,Real.tendsto_exp_atTop.comp ht,hy.1,
      (hw.mono fun _ h' => h'.frequently).frequently⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
end
