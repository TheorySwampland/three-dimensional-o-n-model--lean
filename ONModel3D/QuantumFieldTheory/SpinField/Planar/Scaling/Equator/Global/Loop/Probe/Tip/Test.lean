module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Price

/-! The actual two-parameter sampling of a fixed pair of histories.
The unweighted endpoint bound supplies the required linear decay in
the cutoff, uniformly over the time tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Potential (cutoff_range)

variable {S : Finset Sweep.Site → ℝ} {M a b u T : ℝ} {ρ : ProbabilityMeasure ℝ}
    {t : ℕ → ℝ}

theorem observed_part (hm : SiteBound S M) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r d : Ω → ℝ} (hd : Measurable d) (hr : Measurable r)
    (u : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    Observed μ (fun z => ∫ φ in Ioo x y, gap S (d z) (r z) u φ) := by
  have h : Observed μ (fun z => ∫ φ in x..y, gap S (d z) (r z) u φ) := by
    apply observed_interval (g := fun z => gap S (d z) (r z) u) hxy
    have hh (v : ℝ) : Measurable (fun z : Ω × ℝ => angular S (d z.1) (r z.1) v z.2) :=
      angular_graph S (hd.comp measurable_fst) (hr.comp measurable_fst)
      (measurable_const (a := v)) measurable_snd
    refine ⟨(hh u).sub (hh (π/2)),M+M,?_⟩
    filter_upwards with z
    exact (abs_sub _ _).trans (add_le_add (angular_bound hm ..) (angular_bound hm ..))
  simpa only [intervalIntegral.integral_of_le hxy,integral_Ioc_eq_integral_Ioo] using h

theorem observed_price (hm : SiteBound S M) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r R : Ω → ℝ} (hR : Measurable R) (hr : Observed μ r)
    (u : ℝ) (hb : 0 ≤ b) :
    Observed μ (fun z => price S u b (R z) (r z)) := by
  have hd := hR.add hr.measurable
  have h := (hr.mul hr).mul ((observed_part hm hd hr.measurable u hb).add
    (observed_part hm hd hr.measurable u (sub_le_self π hb)))
  simpa only [price,ends,sq,Pi.add_apply] using h

def amount (S : Finset Sweep.Site → ℝ) (ρ : ProbabilityMeasure ℝ) (T u b s : ℝ) :=
  ∫ z, price S u b (inner s z) (scale s z) ∂product ρ T

theorem test_le (hs : StripEntropy S M) (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2)
    (T s : ℝ) (ha : a ∈ Icc 0 (π/2)) (hb : a ≤ b) (n j : ℕ) :
    test ρ T n s (fun R r => edges S R r a j) ≤
      48 * angleWidth * a * amount S ρ T (Loop.arc (j+5)) b s := by
  have hR := observed_inner hρ T s
  have hr := observed_scale ρ T s
  have hi := weighted (edges_observed hs hR hr ha.2 j) n
  have hj := observed_price hs.site hR.measurable hr (Loop.arc (j+5)) (ha.1.trans hb)
  rw [amount,← integral_const_mul]
  refine integral_mono_ae hi (hj.integrable.const_mul _) ?_
  filter_upwards [supports hρ T,Probe.gap hρ T s] with z hz hm
  have hd : inner s z + scale s z ≤ 3*scale s z := by
    rw [inner]
    linarith only [mul_lt_mul_of_pos_right hz.2.2 hm.pos]
  exact (mul_le_of_le_one_left (edges_nonneg hm hs ha j) (cutoff_range T n z.1).2).trans
    (edges_le hm hs hd ha hb j)

def Tight (S : Finset Sweep.Site → ℝ) (ρ : ProbabilityMeasure ℝ) (T : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, ∃ b C : ℝ, 0 < b ∧ ∀ᶠ i in atTop, amount S ρ T (Loop.arc (j+5)) b (t i) ≤ C

theorem Tight.tips (h : Tight S ρ T t) (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (j : ℕ) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, ∀ n : ℕ,
      test ρ T n (t i) (fun R r => edges S R r a j) ≤ C*a := by
  obtain ⟨b,C,hb,hc⟩ := h j
  refine ⟨48 * angleWidth * C,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hb,Ioc_mem_nhdsGT (half_pos pi_pos)] with a ha ha'
  have hp : 0 ≤ 48 * angleWidth * a :=
    mul_nonneg (mul_nonneg (by norm_num) angleWidth_pos.le) ha.1.le
  filter_upwards [hc] with i hi n
  exact (test_le hs hρ T (t i) ⟨ha.1.le,ha'.2⟩ ha.2 n j).trans
    ((mul_le_mul_of_nonneg_left hi hp).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip
end
