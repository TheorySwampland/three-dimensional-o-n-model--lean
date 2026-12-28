module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Secant

/-! Separate the angular truncation into a short central part and
the difference at the two ends. Both terms have a sign on every
lattice, before any sampling of radii or cutoff times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {S : Finset Sweep.Site → ℝ} {R d r M u v a : ℝ} {n j : ℕ}

def rim (S : Finset Sweep.Site → ℝ) (d r a u : ℝ) :=
  band S d r 0 π u - band S d r a (π-a) u

def central (S : Finset Sweep.Site → ℝ) (R r a : ℝ) :=
  16*((R+r)*r) * long (band S (R+r) r a (π-a))

def omitted (S : Finset Sweep.Site → ℝ) (R r a : ℝ) (j : ℕ) :=
  16*((R+r)*r) * short (j+5) (band S (R+r) r a (π-a))

def edges (S : Finset Sweep.Site → ℝ) (R r a : ℝ) (j : ℕ) :=
  16*((R+r)*r) * (long (rim S (R+r) r a) - short (j+5) (rim S (R+r) r a))

theorem rim_mono (h : Gap d r) (hs : StripEntropy S M) (ha : a ∈ Icc 0 (π/2)) :
    MonotoneOn (rim S d r a) (Icc 0 (π/2)) := by
  intro u hu v hv huv
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) π)]
      (fun φ => density S d r v φ - density S d r u φ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (angular_anti h hs.submod hs.site hu hv huv φ) _)
      (sin_nonneg_of_mem_Icc (Ioc_subset_Icc_self hφ)))
  have hb := intervalIntegral.integral_mono_interval ha.1
    (by linarith only [ha.2] : a ≤ π-a) (sub_le_self _ ha.1) hpos
    ((density_integrable hs.site ..).sub (density_integrable hs.site ..))
  rw [intervalIntegral.integral_sub (density_integrable hs.site ..) (density_integrable hs.site ..),
    intervalIntegral.integral_sub (density_integrable hs.site ..) (density_integrable hs.site ..)] at hb
  unfold rim band
  linarith only [hb]

theorem edges_nonneg (h : Gap (R+r) r) (hs : StripEntropy S M) (ha : a ∈ Icc 0 (π/2))
    (j : ℕ) : 0 ≤ edges S R r a j :=
  mul_nonneg (mul_nonneg (by norm_num) (mul_pos h.large h.pos).le)
    (sub_nonneg.mpr (short_le_long (rim_mono h hs ha) (by omega)))

theorem omitted_nonneg (h : Gap (R+r) r) (hs : StripEntropy S M) (ha : a ∈ Icc 0 (π/2))
    (j : ℕ) : 0 ≤ omitted S R r a j := by
  have hn : 0 < j+5 := by omega
  obtain ⟨h₁,h₂,h₃⟩ := range_short hn
  refine mul_nonneg (mul_nonneg (by norm_num) (mul_pos h.large h.pos).le)
    (mul_nonneg (Nat.cast_nonneg _) (intervalIntegral.integral_nonneg
      (by linarith only [h₁]) fun x hx => ?_))
  exact band_nonneg h hs ha.1 (sub_le_self _ ha.1) (by linarith only [ha.2])
    ⟨h₁.le.trans hx.1,by linarith only [hx.2,h₂,h₃,angleWidth_pos]⟩

theorem split (h : Gap (R+r) r) (hs : StripEntropy S M)
    (ha : a ∈ Icc 0 (π/2)) (j : ℕ) :
    cap S R r j + omitted S R r a j = central S R r a + edges S R r a j := by
  have hn : 0 < j+5 := by omega
  obtain ⟨h₁,h₂,h₃⟩ := range_short hn
  have hq : 3*angleWidth ≤ 4*angleWidth := by linarith only [angleWidth_pos]
  have ha' : Loop.arc (j+5) ≤ 2*Loop.arc (j+5) := by linarith only [h₁]
  have hb {x y : ℝ} := band_integrable (u := x) (v := y) h hs (le_refl 0) (le_refl π) pi_pos.le
  have hc {x y : ℝ} := band_integrable (u := x) (v := y) h hs ha.1 (sub_le_self π ha.1) (by linarith only [ha.2])
  have hd := h₁.le.trans (ha'.trans h₂)
  have he := h₂.trans (hq.trans h₃)
  rw [cap_eq h hs]
  unfold omitted central edges rim long short
  rw [intervalIntegral.integral_sub (hb hd h₃ hq) (hc hd h₃ hq),
    intervalIntegral.integral_sub (hb h₁.le he ha') (hc h₁.le he ha')]
  ring

theorem compare (h : Gap (R+r) r) (hs : StripEntropy S M)
    (ha : a ∈ Icc 0 (π/2)) (j : ℕ) :
    central S R r a ≤ cap S R r j + omitted S R r a j ∧
      cap S R r j ≤ central S R r a + edges S R r a j := by
  rw [← split h hs ha j]
  exact ⟨(le_add_of_nonneg_right (edges_nonneg h hs ha j)).trans_eq (split h hs ha j).symm,
    le_add_of_nonneg_right (omitted_nonneg h hs ha j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
