module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Diagonal
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected

/-! The physical plane suffices for the four-point test. Continue each
of the two crossing equalities across one transverse disk. Its imaginary
diameter gives the independent real coordinates for differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Spectrum

open Filter Metric MeasureTheory Branch
open scoped Topology

/-- The exchange of points one and three in the ordinary Euclidean
plane, with one complex log-odds coordinate and its conjugate. -/
def CrossesPlane (ν : Spectrum) (Δ : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ),
    physical ν Δ z .singlet + physical ν Δ z .odd =
      physical ν Δ (-z) .singlet + physical ν Δ (-z) .odd ∧
    physical ν Δ z .singlet - physical ν Δ z .odd = physical ν Δ (-z) .charged

variable {ν : Spectrum} {Δ e : ℝ}

private theorem on_disk {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hg : DifferentiableOn ℂ g (ball 0 r))
    (he : ∀ u : ℝ, |u| < r → f u = g u) : Set.EqOn f g (ball 0 r) := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    have hm : Set.MapsTo Complex.ofReal {(0 : ℝ)}ᶜ {(0 : ℂ)}ᶜ := by
      intro x hx
      simpa using hx
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin hm
  have hu : ∀ᶠ u in 𝓝[≠] (0 : ℝ), |u| < r :=
    eventually_nhdsWithin_of_eventually_nhds
      (continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa only [abs_zero] using hr)))
  exact (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hr)
    (ht.frequently ((hu.mono he).frequently))

private theorem neg_disk {r : ℝ} {f : ℂ → ℂ} (h : DifferentiableOn ℂ f (ball 0 r)) :
    DifferentiableOn ℂ (fun w => f (-w)) (ball 0 r) :=
  h.comp differentiable_id.neg.differentiableOn (fun w hw => by
    simpa only [Pi.neg_apply, id_eq, mem_ball, dist_zero_right, norm_neg] using hw)

private theorem CrossesPlane.transverse (h : CrossesPlane ν Δ) (hs : Supported ν) (hr : Room ν) :
    ∃ r > (0 : ℝ), ∀ t : ℝ, |t| < r → ∀ w ∈ ball (0 : ℂ) r,
      extension ν Δ .singlet t w + extension ν Δ .odd t w =
        extension ν Δ .singlet (-t) (-w) + extension ν Δ .odd (-t) (-w) ∧
      extension ν Δ .singlet t w - extension ν Δ .odd t w =
        extension ν Δ .charged (-t) (-w) := by
  obtain ⟨r, hpos, hS, hA, hT, hplane⟩ :=
    ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))).and
      ((hr.extension_holomorphic hs Δ .singlet).and
      ((hr.extension_holomorphic hs Δ .odd).and
      ((hr.extension_holomorphic hs Δ .charged).and (disk (regular_near.and h)))))).exists
  refine ⟨r, hpos, ?_⟩
  intro t ht w hw
  have ht' : |-t| < r := by rwa [abs_neg]
  have he (u : ℝ) (hu : |u| < r) :
      extension ν Δ .singlet t u + extension ν Δ .odd t u =
        extension ν Δ .singlet (-t) (-↑u) + extension ν Δ .odd (-t) (-↑u) ∧
      extension ν Δ .singlet t u - extension ν Δ .odd t u =
        extension ν Δ .charged (-t) (-↑u) := by
    have hu' : (u : ℂ) ∈ ball 0 r := by simpa [mem_ball] using hu
    have hneg : ((-u : ℝ) : ℂ) ∈ ball 0 r := by simpa [mem_ball] using hu
    obtain ⟨hreg, heq⟩ := (hplane t ht _ hu').1
    have hreg' := (hplane (-t) ht' _ hneg).1.1
    simp only [← Complex.ofReal_neg, extension_physical ν Δ _ _ _ hreg,
      extension_physical ν Δ _ _ _ hreg']
    rw [Complex.ofReal_neg, left_neg]
    exact_mod_cast heq
  refine ⟨?_, ?_⟩
  · exact on_disk hpos ((hS t ht).add (hA t ht))
      (neg_disk ((hS (-t) ht').add (hA (-t) ht'))) (fun u hu => (he u hu).1) hw
  · exact on_disk hpos ((hS t ht).sub (hA t ht))
      (neg_disk (hT (-t) ht')) (fun u hu => (he u hu).2) hw

/-- Independent real crossing follows by continuation from the physical
pair of conjugate radial coordinates. -/
theorem CrossesPlane.reflects (h : CrossesPlane ν Δ) (hs : Supported ν) (hr : Room ν) :
    Reflects ν Δ := by
  obtain ⟨r, hr', he⟩ := h.transverse hs hr
  have h₁ : Continuous (fun p : ℝ × ℝ => |(p.1 + p.2) / 2|) := by fun_prop
  have h₂ : Continuous (fun p : ℝ × ℝ => |(p.1 - p.2) / 2|) := by fun_prop
  filter_upwards [h₁.continuousAt.eventually (gt_mem_nhds (by simpa using hr')),
    h₂.continuousAt.eventually (gt_mem_nhds (by simpa using hr'))] with p ht hu
  obtain ⟨a, b⟩ := p
  have hw : -Complex.I * ↑((a - b) / 2) ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact hu
  have hm := he _ ht _ hw
  have hc : -((a + b) / 2) = (-a + -b) / 2 := by ring
  have hd : -(-Complex.I * ↑((a - b) / 2)) = -Complex.I * ↑((-a - -b) / 2) := by
    push_cast
    ring
  rw [hc, hd] at hm
  simp only [extension_split] at hm
  change radial ν Δ (a, b) .singlet + radial ν Δ (a, b) .odd =
    radial ν Δ (-a, -b) .singlet + radial ν Δ (-a, -b) .odd ∧
    radial ν Δ (a, b) .singlet - radial ν Δ (a, b) .odd = radial ν Δ (-a, -b) .charged
  exact_mod_cast hm

/-- Physical crossing and diagonal convergence force a spin-zero
contribution strictly below the simultaneous threshold. -/
theorem CrossesPlane.scalar_band (h : CrossesPlane ν Δ) (hs : Supported ν)
    (hd : Diagonal ν Δ) (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4) :
    0 < ν .singlet {x | x.2 = 0 ∧ 1 ≤ x.1 ∧ x.1 < min (4 * Δ) (11 / 4)} :=
  (h.reflects hs hd.room).scalar_band hs hd.room hl hu

/-- The T41 strict bound from the three Euclidean charge assignments. -/
theorem CrossesPlane.strict_upper (h : CrossesPlane ν Δ) (hs : Supported ν)
    (hd : Diagonal ν Δ) (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4)
    (he : ∀ᵐ x ∂ν .singlet, e ≤ x.1) :
    e < min (4 * Δ) (11 / 4) :=
  (h.reflects hs hd.room).upper_of_diagonal hs hd hl hu he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Spectrum
