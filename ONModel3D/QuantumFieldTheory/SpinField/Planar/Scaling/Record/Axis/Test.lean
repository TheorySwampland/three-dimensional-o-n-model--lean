module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Concentration

/-! The inner cube shrinks in physical coordinates and the outer
cube exhausts space. The mass between them is negligible. A common
sequence of indices works for every compactly supported continuous
test of the normalized charge kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian QFTInfra.Foundation
open IntegerCharge.Growth.History (State)
open Harmonic.Spatial (point)
open Charge (kernel mass)
open scoped Topology

variable {ν : State}

private theorem sum_estimate (hν : IsFreeBoundaryState betaChi ν)
    {f : Site → ℝ} {ε : ℝ} {s : Finset Site} (h : ∀ x ∈ s, |f x| ≤ ε) :
    |∑ x ∈ s, kernel ν x * f x| ≤ (∑ x ∈ s, kernel ν x) * ε := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [abs_mul,abs_of_nonneg (Charge.kernel_nonneg hν _)]
  exact mul_le_mul_of_nonneg_left (h x hx) (Charge.kernel_nonneg hν _)

private theorem test_estimate (hν : IsFreeBoundaryState betaChi ν)
    {r s R : ℕ} (hr : r ≤ s) (hs : s ≤ R) {f : Site → ℝ} {a ε B δ : ℝ}
    (he : 0 < ε) (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hb : ∀ x, |f x| ≤ B) (h : ∀ x ∈ box r, |f x - a| ≤ ε)
    (hf : ∀ x ∉ box R, f x = 0)
    (hm : mass ν R - mass ν r ≤ δ * mass ν r) :
    |(∑' x : Site, kernel ν x * f x) / mass ν s - a| ≤ ε + δ * (B + |a|) := by
  have h₁ := Charge.mass_mono hν hr
  have h₂ := Charge.mass_mono hν hs
  have h₃ := Charge.mass_pos hν s
  have hsub := Critical.Cut.box_subset (hr.trans hs)
  let E := box R \ box r
  have hu : (∑ x ∈ E, kernel ν x) = mass ν R - mass ν r :=
    eq_sub_of_add_eq (Finset.sum_sdiff (f := kernel ν) hsub)
  have ho := sum_estimate hν (s := E) (f := f) (ε := B) (fun x _ => hb x)
  rw [hu] at ho
  have hi := sum_estimate hν (s := box r) (f := fun x => f x - a) (ε := ε) h
  have ht : (∑' x : Site, kernel ν x * f x) - mass ν s * a =
      (∑ x ∈ E, kernel ν x * f x) + (∑ x ∈ box r, kernel ν x * (f x - a)) -
        (mass ν s - mass ν r) * a := by
    rw [tsum_eq_sum (s := box R) (fun x hx => by rw [hf x hx,mul_zero]),
      ← Finset.sum_sdiff (f := fun x => kernel ν x * f x) hsub]
    simp only [E,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass]
    ring
  rw [div_sub' h₃.ne', abs_div, abs_of_pos h₃, div_le_iff₀ h₃, ht]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
  have hd' := hm.trans (mul_le_mul_of_nonneg_left h₁ hd)
  have hx : mass ν s - mass ν r ≤ δ * mass ν s :=
    (sub_le_sub_right h₂ (mass ν r)).trans hd'
  exact (add_le_add (add_le_add (ho.trans (mul_le_mul_of_nonneg_right hd' hB))
    (hi.trans (mul_le_mul_of_nonneg_right h₁ he.le)))
    (mul_le_mul_of_nonneg_right hx (abs_nonneg a))).trans_eq (by ring)

/-- Convergence against all continuous compactly supported test
functions, in units of the full charge mass of the middle cube. -/
theorem dirac_of_thin (hν : IsFreeBoundaryState betaChi ν) {u : ℕ → ℕ}
    (h : ∀ n : ℕ, mass ν (2^(u n+2*n)) - mass ν (2^(u n)) ≤
      (1 / ((n:ℝ)+1)) * mass ν (2^(u n)))
    {f : Point 2 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n => (∑' x : Site, kernel ν x * f (point (u n+n) x)) /
      mass ν (2^(u n+n))) atTop (𝓝 (f 0)) := by
  obtain ⟨L,hL⟩ := hc.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨B,hB⟩ := hc.isCompact.exists_bound_of_continuousOn hf.continuousOn
  have hb (x) : |f x| ≤ |B| := by
    by_cases hx : f x = 0
    · rw [hx,abs_zero]; exact abs_nonneg _
    rw [← Real.norm_eq_abs]
    exact (hB x (subset_tsupport f hx)).trans (le_abs_self B)
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have he := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (|B| + |f 0|)
  rw [zero_mul] at he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,hf'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) _ (half_pos hε)
  filter_upwards [ht.eventually_ge_atTop L,ht.inv_tendsto_atTop.eventually_lt_const hd,
    he.eventually_lt_const (half_pos hε)] with n hn hn' hn''
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (test_estimate hν (r := 2^(u n)) (R := 2^(u n+2*n))
    (f := fun x => f (point (u n+n) x)) (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega)) (half_pos hε) (abs_nonneg B)
    (by positivity) (fun x => hb _) ?_ ?_ (h n)) ?_
  · intro x hx
    rw [← Real.dist_eq]
    exact (hf' (by rw [dist_zero_right]; exact (inner_norm hx).trans_lt hn')).le
  · intro x hx
    by_contra hnz
    exact hx (outer_norm ((hL _ (subset_tsupport f hnz)).trans hn))
  · linarith only [hn'']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
