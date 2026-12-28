module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Rim

/-! Boundedness at each finite mesh is enough for the two nested
angle integrals. No convergence of individual angular pressures is
used in these estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R d r u v : Ω → ℝ} {S : Finset Sweep.Site → ℝ} {M a b : ℝ}

theorem observed_interval {g : Ω → ℝ → ℝ} (hab : a ≤ b)
    (hg : Observed (μ.prod (volume.restrict (Ioc a b))) (Function.uncurry g)) :
    Observed μ (fun x => ∫ y in a..b, g x y) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine ⟨hg.measurable.stronglyMeasurable.integral_prod_right.measurable,?_⟩
  obtain ⟨C,hc⟩ := hg.bounded
  refine ⟨∫ _ in Ioc a b, C,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with x hx
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_const C) (hx.mono fun _ h => by
    rw [Real.norm_eq_abs]; exact h)

theorem density_observed (hs : StripEntropy S M)
    (hd : Measurable d) (hr : Measurable r) (hu : Measurable u) (hv : Measurable v) :
    Observed μ (fun x => density S (d x) (r x) (u x) (v x)) := by
  have hh := (rootMean_antitone hs.submod hs.site).measurable.comp hr
  refine ⟨(measurable_sin.comp hv).mul (hh.sub (angular_graph S hd hr hu hv)),2*M,?_⟩
  filter_upwards with x
  rw [density,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add (rootMean_abs_le hs.site _) (angular_bound hs.site ..)

theorem band_observed (hs : StripEntropy S M) (hd : Measurable d)
    (hr : Measurable r) (hu : Measurable u) (hab : a ≤ b) :
    Observed μ (fun x => band S (d x) (r x) a b (u x)) :=
  observed_interval (g := fun x => density S (d x) (r x) (u x)) hab
    (density_observed hs (hd.comp measurable_fst) (hr.comp measurable_fst)
      (hu.comp measurable_fst) measurable_snd)

theorem central_observed (hs : StripEntropy S M) (hR : Observed μ R) (hr : Observed μ r)
    (ha : a ≤ π/2) : Observed μ (fun x => central S (R x) (r x) a) := by
  have hd := hR.add hr
  refine ((Observed.const μ 16).mul (hd.mul hr)).mul ?_
  apply observed_interval (g := fun x => band S (R x+r x) (r x) a (π-a))
    (by linarith only [angleWidth_pos] : 3*angleWidth ≤ 4*angleWidth)
  exact band_observed hs (hd.measurable.comp measurable_fst)
    (hr.measurable.comp measurable_fst) measurable_snd (by linarith only [ha])

theorem omitted_observed (hs : StripEntropy S M) (hR : Observed μ R)
    (hr : Observed μ r) (ha : a ≤ π/2) (j : ℕ) :
    Observed μ (fun x => omitted S (R x) (r x) a j) := by
  have hd := hR.add hr
  refine ((Observed.const μ 16).mul (hd.mul hr)).mul
    ((Observed.const μ (↑(j+5:ℕ):ℝ)).mul ?_)
  apply observed_interval (g := fun x => band S (R x+r x) (r x) a (π-a))
    (by linarith only [Lattice.angle_pos (by omega : 0 < j+5)] :
      Loop.arc (j+5) ≤ 2*Loop.arc (j+5))
  exact band_observed hs (hd.measurable.comp measurable_fst)
    (hr.measurable.comp measurable_fst) measurable_snd (by linarith only [ha])

theorem rim_observed (hs : StripEntropy S M) (hd : Measurable d)
    (hr : Measurable r) (hu : Measurable u) (ha : a ≤ π/2) :
    Observed μ (fun x => rim S (d x) (r x) a (u x)) :=
  (band_observed hs hd hr hu pi_pos.le).sub
    (band_observed hs hd hr hu (show a ≤ π-a by linarith only [ha]))

theorem edges_observed (hs : StripEntropy S M) (hR : Observed μ R)
    (hr : Observed μ r) (ha : a ≤ π/2) (j : ℕ) :
    Observed μ (fun x => edges S (R x) (r x) a j) := by
  have hd := hR.add hr
  have hi (c e : ℝ) (h : c ≤ e) :
      Observed μ (fun x => ∫ u in c..e, rim S (R x+r x) (r x) a u) :=
    observed_interval (g := fun x => rim S (R x+r x) (r x) a) h
      (rim_observed hs (hd.measurable.comp measurable_fst)
        (hr.measurable.comp measurable_fst) measurable_snd ha)
  exact ((Observed.const μ 16).mul (hd.mul hr)).mul
    ((hi _ _ (by linarith only [angleWidth_pos] : 3*angleWidth ≤ 4*angleWidth)).sub
      ((Observed.const μ (↑(j+5:ℕ):ℝ)).mul (hi _ _
        (by linarith only [Lattice.angle_pos (by omega : 0 < j+5)] :
          Loop.arc (j+5) ≤ 2*Loop.arc (j+5)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
