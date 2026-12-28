module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Flat

/-! # Constancy below residual degree one half

The derivative of each tangential Gaussian average at the boundary
vanishes by evenness. Reflection positivity propagates this equality
through the whole positive half-line. Concentrating the Gaussian
recovers the value on the normal itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {a : Space} {q r : ℝ} {g : Space → ℝ} {t s : ℝ}

theorem Chart.pt_zero (c : Chart a) (t : ℝ) : c.pt t 0 = t • a := by
  rw [c.pt_eq]
  simp [Chart.pt]

theorem Slice.axis_antitone (h : Slice q a g) :
    AntitoneOn (fun t : ℝ => g (t • a)) (Ioi 0) := by
  intro s hs t _ hst
  rcases hst.eq_or_lt with he|ht
  · rw [he]
  have hs' : 0 < s := hs
  obtain ⟨c⟩ := chart_exists h.unit
  let P (u : ℝ) := g ((s+u) • a)
  have h₂ (u : ℝ) (hu : 0 < u) : 2 * P u ≤ P 0 + P (2*u) := by
    have hp := c.row_pair h.positive (half_pos hs') (add_pos (half_pos hs') hu) (-1)
      Unit (fun _ => 0) (fun _ => 1)
    have he : s/2+(s/2+u) = s+u := by ring
    have hf : s/2+u+(s/2+u) = s+2*u := by ring
    simp only [Fintype.sum_unique, one_mul, sub_self, Chart.row, c.pt_zero,
      he, hf, add_halves] at hp
    simp only [P, add_zero]
    linarith
  obtain ⟨B,_,hb⟩ := c.row_bound h.toGrowth hs'
  have hb' : ∃ B : ℝ, ∀ u : ℝ, 1 ≤ u → P u ≤ B := by
    refine ⟨B, fun u hu => ?_⟩
    have hh := hb (s+u) (by linarith [le_abs_self (s+u)]) 0
    rw [Chart.row,c.pt_zero] at hh
    exact (le_abs_self _).trans hh
  have hh := normal_upper h₂ hb' (sub_pos.mpr ht)
  simpa [P] using hh

theorem Chart.probe_constant (c : Chart a) (h : Slice q a g) (he : ∀ x, g (-x) = g x)
    (hd : Regular q g) (hq : q < 1/2) (hr : 0 < r) (ht : 0 < t) :
    probe r (c.row g t) = probe r (c.row g 0) :=
  normal_constant (c.probe_deriv_zero h he hd hr hq)
    (c.probe_doubling h hr (by linarith)) (c.probe_bound h.toGrowth hr) ht

theorem Slice.axis_constant (h : Slice q a g) (he : ∀ x, g (-x) = g x)
    (hd : Regular q g) (hq : q < 1/2) (ht : 0 < t) (hs : 0 < s) :
    g (t • a) = g (s • a) := by
  obtain ⟨c⟩ := chart_exists h.unit
  suffices hh : ∀ u v : ℝ, 0 < u → 0 < v → g (u • a) ≤ g (v • a) from
    le_antisymm (hh _ _ ht hs) (hh _ _ hs ht)
  intro u v hu hv
  by_contra! hlt
  let f (z : Plane) := c.row g u z - c.row g v z
  have hf : Continuous f := (c.row_cont h.toGrowth hu.ne').sub (c.row_cont h.toGrowth hv.ne')
  obtain ⟨B,_,hb⟩ := c.row_bound h.toGrowth hu
  obtain ⟨C,_,hc⟩ := c.row_bound h.toGrowth hv
  have hbd (z : Plane) : |f z| ≤ B+C :=
    (abs_sub _ _).trans (add_le_add (hb _ (le_abs_self u) _) (hc _ (le_abs_self v) _))
  have h0 : 0 < f 0 := by simpa only [f, Chart.row, c.pt_zero] using sub_pos.mpr hlt
  obtain ⟨R,hR,hr⟩ := ((probe_eventually_pos hf hbd h0).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have hpos := sq_pos_of_pos hr
  have hdiff : probe (R^2) f = probe (R^2) (c.row g u) - probe (R^2) (c.row g v) := by
    unfold probe
    simp only [f,mul_sub]
    exact integral_sub (c.row_integrable h.toGrowth hpos hu.ne')
      (c.row_integrable h.toGrowth hpos hv.ne')
  rw [hdiff,c.probe_constant h he hd hq hpos hu,c.probe_constant h he hd hq hpos hv,
    sub_self] at hR
  exact lt_irrefl _ hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
