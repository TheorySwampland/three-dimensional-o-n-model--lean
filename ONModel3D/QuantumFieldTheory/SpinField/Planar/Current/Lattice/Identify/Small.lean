module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Limit

/-!
# Decay of every antisymmetric pair at zero spin-one coefficient
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical QFTInfra.Foundation QFTInfra.CFT Stress
open Critical.Interaction hiding radius
open Filter Stress.Geometry
open Stress.Insertion.Radial
open Stress.Shear (endpoints endpoints_good)
open Current.SpinOne (labels sign shell squareScale squareScale_pos square_eq square_direction)
open Stress.Shear.Angle (e radius_e)
open scoped Topology RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {Δ r : ℝ} {x y : Config 2 2}

/-- Half of the difference of the two points. -/
def half (y : Config 2 2) : Point 2 := (1 / 2 : ℝ) • (y 0 - y 1)

def center (y : Config 2 2) : Point 2 := (1 / 2 : ℝ) • (y 0 + y 1)

theorem half_ne (hy : Good y) : half y ≠ 0 := by
  refine smul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h => ?_)
  exact absurd (hy.1 h) (by decide)

theorem half_continuous : Continuous half := by unfold half; fun_prop

theorem center_continuous : Continuous center := by unfold center; fun_prop

/-- After subtracting its center a scaled pair is a diameter. -/
theorem centered (hy : half y ≠ 0) (t : ℝ) :
    (fun i => (t • y) i - t • center y) =
      endpoints (t * radius (half y)) ((radius (half y))⁻¹ • half y) := by
  have hr := (radius_pos hy).ne'
  have he : (t * radius (half y)) • ((radius (half y))⁻¹ • half y) = t • half y := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hr, mul_one]
  funext i
  rw [endpoints, he]
  fin_cases i <;> simp only [Pi.smul_apply, center, half, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> module

/-- The centered pair in terms of the spin-one square. -/
theorem diameter_norm (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hr : 0 < r) (hr' : r < 1) {n : Point 2} (hn : radius n = 1) :
    ‖wedge G Δ (endpoints r n)‖ = r ^ (2 - 2 * Δ) *
      Real.sqrt (spinOneSquare P Δ (e 0) r / squareScale Δ) := by
  have hs := squareScale_pos Δ
  have hp := Real.rpow_pos_of_pos hr (2 * Δ)
  have he : ‖shell G Δ r n‖ ^ 2 = (r ^ 2) ^ 2 * (spinOneSquare P Δ (e 0) r / squareScale Δ) := by
    rw [← square_direction hc hm hr hr' hn (radius_e 0), square_eq hc hm hr hr' hn]
    field_simp
  have hq : ‖shell G Δ r n‖ = r ^ 2 * Real.sqrt (spinOneSquare P Δ (e 0) r / squareScale Δ) := by
    rw [← Real.sqrt_sq (norm_nonneg (shell G Δ r n)), he, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [shell_wedge, norm_smul, Real.norm_of_nonneg hp.le] at hq
  rw [Real.rpow_sub hr, Real.rpow_ofNat, div_mul_eq_mul_div, eq_div_iff hp.ne', mul_comm, hq]

theorem wedge_small (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (h₀ : HasSpinOne P Δ 0) (hy : Good y) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[>] 0))
    {Y : ℕ → Config 2 2} (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun k => τ k ^ (2 * Δ - 2) * ‖wedge G Δ (τ k • Y k)‖) atTop (𝓝 0) := by
  obtain ⟨ht, hp⟩ := tendsto_nhdsWithin_iff.mp hτ
  have ht₂ : Tendsto (fun k => τ k ^ 2) atTop (𝓝 0) := by simpa using ht.pow 2
  have hv : Tendsto (fun k => τ k ^ 2 • center (Y k)) atTop (𝓝 0) := by
    simpa using ht₂.smul ((center_continuous.tendsto y).comp hY)
  have hx := moved_limit hy hY hv
  have hρ : Tendsto (fun k => radius (half (Y k))) atTop (𝓝 (radius (half y))) :=
    ((continuous_radius.comp half_continuous).tendsto y).comp hY
  have hρ₀ := radius_pos (half_ne hy)
  have hs : Tendsto (fun k => τ k ^ 2 * radius (half (Y k))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht₂.mul hρ, ?_⟩
    filter_upwards [hp, hρ.eventually_const_lt hρ₀] with k h₁ h₂
    exact mul_pos (pow_pos h₁ 2) h₂
  have hsize : ContinuousAt (size Δ (n := 2)) y := (scale_smooth hy Δ Finset.univ).continuousAt
  have h₁ := ((hsize.tendsto.comp hY).inv₀ (size_pos Δ hy).ne').mul (hsize.tendsto.comp hx)
  have h₂ := h₁.mul ((wedge_continuousAt hc hy).norm.tendsto.comp hx)
  have h₃ : Tendsto (fun k => Real.sqrt
      (spinOneSquare P Δ (e 0) (τ k ^ 2 * radius (half (Y k))) / squareScale Δ)) atTop (𝓝 0) := by
    have h := (((h₀ (e 0) (radius_e 0)).comp hs).div_const (squareScale Δ)).sqrt
    simpa using h
  have h₄ := (h₂.mul ((hρ.rpow_const (p := 2 - 2 * Δ) (.inl hρ₀.ne')).mul h₃)).sqrt
  simp only [mul_zero, Real.sqrt_zero] at h₄
  refine squeeze_zero' (hp.mono fun k hk => ?_) ?_ h₄
  · exact mul_nonneg (Real.rpow_nonneg (show 0 ≤ τ k from (show 0 < τ k from hk).le) _)
      (norm_nonneg _)
  filter_upwards [hp, hY.eventually hy.eventually, hx.eventually hy.eventually,
    ht.eventually_lt_const zero_lt_one, (tendsto_nhdsWithin_iff.mp hs).1.eventually_lt_const
      zero_lt_one, (tendsto_nhdsWithin_iff.mp hs).2] with k h h' hx' h₁' hs₁ hs₀
  have h0 : 0 < τ k := h
  have hr : 0 < radius (half (Y k)) := radius_pos (half_ne h')
  have hs₀' : 0 < τ k ^ 2 * radius (half (Y k)) := hs₀
  have hn : radius ((radius (half (Y k)))⁻¹ • half (Y k)) = 1 := by
    rw [radius_smul (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne']
  have hc' := centered (half_ne h') (τ k ^ 2)
  have hg : Good (fun i => (τ k ^ 2 • Y k) i - τ k ^ 2 • center (Y k)) := by
    rw [hc']
    exact endpoints_good hs₀' hs₁ _ hn
  have hsq : ‖wedge G Δ (τ k • Y k)‖ ^ 2 =
      (size Δ (Y k))⁻¹ * size Δ (moved (Y k) (τ k ^ 2 • center (Y k))) *
        ⟪wedge G Δ (moved (Y k) (τ k ^ 2 • center (Y k))),
          wedge G Δ (endpoints (τ k ^ 2 * radius (half (Y k)))
            ((radius (half (Y k)))⁻¹ • half (Y k)))⟫ := by
    rw [← real_inner_self_eq_norm_sq, wedge_shrink hc h' (h'.shrink h0 h₁'.le) h0 h₁'.le,
      smul_smul, ← sq, wedge_move hc h' (h'.shrink (pow_pos h0 2) (pow_le_one₀ h0.le h₁'.le))
        hx' hg, hc']
  refine Real.le_sqrt_of_sq_le ?_
  have hp₁ : (τ k ^ (2 * Δ - 2)) ^ 2 * (τ k ^ 2 * radius (half (Y k))) ^ (2 - 2 * Δ) =
      radius (half (Y k)) ^ (2 - 2 * Δ) := by
    rw [Real.mul_rpow (by positivity) hr.le, ← Real.rpow_natCast_mul h0.le,
      ← Real.rpow_mul_natCast h0.le, ← mul_assoc, ← Real.rpow_add h0,
      show (2 * Δ - 2) * ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * (2 - 2 * Δ) = 0 by push_cast; ring,
      Real.rpow_zero, one_mul]
  have hz : 0 ≤ (size Δ (Y k))⁻¹ * size Δ (moved (Y k) (τ k ^ 2 • center (Y k))) :=
    mul_nonneg (inv_nonneg.mpr (size_pos Δ h').le) (size_pos Δ hx').le
  rw [mul_pow, hsq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hz)
    (sq_nonneg _)).trans_eq ?_
  rw [diameter_norm hc hm hs₀' hs₁ hn]
  simp only [Function.comp_apply]
  rw [← hp₁]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
