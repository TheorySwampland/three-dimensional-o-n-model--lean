module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The first angle bound precedes the identification of any potential.
The aperture comparison pays a summable loss between consecutive angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Window (Transport table)

/-- At individual fixed apertures the bound may depend on the aperture.
An unbounded sequence of such apertures suffices. -/
def Local (M : ℕ → ℝ → ℝ) : Prop :=
  ∃ᶠ i in atTop, ∃ C : ℝ, ∀ᶠ s in atTop, |M i s| ≤ C

/-- Once the angle is fixed the mesh threshold can depend on it.
The constant itself is uniform in angle. -/
def Ceiling (M : ℕ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ᶠ s in atTop, |M i s| ≤ C

theorem Local.ceiling {M : ℕ → ℝ → ℝ} {T w : ℕ → ℝ} {D : ℝ}
    (h : Local M) (ht : Transport M T w D) : Ceiling M := by
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp ht.cost _ zero_lt_one
  obtain ⟨N, hN⟩ := F.exists_nat_subset_range
  obtain ⟨j, ⟨C, hj⟩, hc, hjN⟩ := (Frequently.and_eventually h
    (ht.chain.and (eventually_ge_atTop N))).exists
  obtain ⟨r, hr⟩ := hj.exists
  have hC := (abs_nonneg _).trans hr
  have hA : (0 : ℝ) ≤ 1 := zero_le_one
  refine ⟨C + 1, add_nonneg hC hA, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk
  let d := D * ((k : ℝ) - j)
  have hs : Tendsto (fun s : ℝ => s - d) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-d) tendsto_id
  filter_upwards [hj, eventually_ge_atTop (T k), hs.eventually hj,
    hs.eventually_ge_atTop (T k)] with s h₁ h₂ h₃ h₄
  have hd : Disjoint (Finset.Ico j k) F := by
    refine Finset.disjoint_left.mpr fun d hd hdF => ?_
    exact (Finset.mem_range.mp (hN hdF)).not_ge (hjN.trans (Finset.mem_Ico.mp hd).1)
  have hpay := hF _ hd
  rw [Real.norm_eq_abs] at hpay
  have hb := (hc j k le_rfl hk (s - d) h₄).2
  rw [show s - d + D * ((k : ℝ) - j) = s from sub_add_cancel _ _] at hb
  exact abs_le.mpr ⟨by linarith only [hb, (abs_lt.mp hpay).2, (abs_le.mp h₃).1],
    (hc j k le_rfl hk s h₂).1.trans ((abs_le.mp h₁).2.trans (le_add_of_nonneg_right hA))⟩

variable {F : ℝ × ℝ → ℝ} {G L : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
  {z c C B K H E : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → ℝ} {R : ℝ}

/-- Truncating the raw derivative lower bound at zero avoids needing
any cofinal upper bound on the arms. In particular, no angular limit
is used to prove the first common ceiling. -/
theorem Local.of_pulse (hloc : Local (table F z)) (hs : Window.Secant F G z c C)
    (hc : 0 < c) (hl : Window.Pulse.Lattice L X B K H E)
    (hK : 0 ≤ K) (hH : 0 < H) (hE : 0 < E)
    (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R)
    (havg : Window.Pulse.Average L X G ρ x y) : Ceiling (table F z) := by
  let g v t := min (G v t) 0
  have hcut : Window.Secant F g z c C := by
    refine { hs with lower := fun s u v hu hv hv' => ?_ }
    exact (sub_le_sub (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (half_pos Real.pi_pos).le) le_rfl).trans (hs.lower s u v hu hv hv')
  obtain ⟨A, hA, ha⟩ := hl.averaged hK hH hE hxy havg
  have hlow : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsBoundedUnder (· ≥ ·) atTop (g v) ∧
      -(2 * A * v ^ Window.Pulse.exponent) ≤ liminf (g v) atTop := by
    filter_upwards [ha, self_mem_nhdsWithin] with v hv hv'
    have h0 := neg_nonpos.mpr (mul_nonneg (mul_nonneg zero_le_two hA.le)
      (Real.rpow_nonneg (show 0 < v from hv').le Window.Pulse.exponent))
    have hh : Window.Pulse.TailLower (g v) (-(2 * A * v ^ Window.Pulse.exponent)) :=
      fun b hb => (hv b hb).mono fun _ hu => le_min hu (hb.le.trans h0)
    exact hh.real (IsCoboundedUnder.of_frequently_le
      (a := 0) (Eventually.frequently (.of_forall fun _ => min_le_right _ _)))
  obtain ⟨_, han⟩ := hcut.angle (mul_nonneg zero_le_two hA.le) hlow
  exact hloc.ceiling (han.compare
    (Window.summable_lossRate _ (lt_min Window.Pulse.exponent_pos (half_pos zero_lt_one)))
    (div_nonneg (by norm_num) hc.le) (div_mul_cancel₀ 16 hc.ne').ge).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
