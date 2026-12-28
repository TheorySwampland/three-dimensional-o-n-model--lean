module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Profile

/-! Along geometric sequences the square of a radial packet is
logarithmically convex. A bound with arbitrarily small power loss
therefore implies monotonicity and a finite scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Insertion.Radial
open scoped Topology

namespace Shear

/-- Growth below every inverse power near a positive zero width. -/
def Subpower (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun h => h ^ ε * f h) (𝓝[>] 0) (𝓝 0)

theorem Subpower.of_bound {f : ℝ → ℝ} {C : ℝ}
    (hb : ∀ᶠ h in 𝓝[>] 0, ‖f h‖ ≤ C) : Subpower f := by
  intro ε hε
  have hp : Tendsto (fun h : ℝ => h ^ ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hε.ne'] using
      ((Real.continuous_rpow_const hε.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht := hp.norm.mul_const C
  rw [norm_zero, zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hb] with h hh
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

variable {f : ℝ → ℝ}

/-- Logarithmic convexity only along positive geometric triples strictly
inside the chart. -/
def GeometricConvex (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → ∀ y : ℝ, 0 < y → y < 1 → ∀ z : ℝ, 0 < z →
    z ^ 2 = x * y → f z ^ 2 ≤ f x * f y

private theorem GeometricConvex.mul_power (hc : GeometricConvex f) (ε : ℝ) :
    GeometricConvex (fun r => r ^ ε * f r) := by
  intro x hx hx' y hy hy' z hz he
  have hw : (z ^ ε) ^ 2 = x ^ ε * y ^ ε := by
    rw [← Real.rpow_mul_natCast hz.le, mul_comm ε, Real.rpow_natCast_mul hz.le, he,
      Real.mul_rpow hx.le hy.le]
  dsimp only
  rw [mul_pow, hw, mul_mul_mul_comm (x ^ ε) (f x)]
  exact mul_le_mul_of_nonneg_left (hc x hx hx' y hy hy' z hz he) (by positivity)

private theorem GeometricConvex.monotone_of_zero (hc : GeometricConvex f)
    (hn : ∀ r : ℝ, 0 < r → r < 1 → 0 ≤ f r) (hl : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    MonotoneOn f (Set.Ioo 0 1) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  let q := x / y
  have hq : 0 < q := div_pos hx hy
  have hq' : q < 1 := (div_lt_one hy).mpr hxy
  let u (n : ℕ) := y * q ^ n
  have hu (n) : 0 < u n := mul_pos hy (pow_pos hq n)
  have hu' (n) : u n < 1 := by
    apply lt_of_le_of_lt _ hy'
    exact mul_le_of_le_one_right hy.le (pow_le_one₀ hq.le hq'.le)
  have htu : Tendsto u atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hu⟩
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul y
  have hf (n) : 0 ≤ f (u n) := hn _ (hu n) (hu' n)
  have hu1 : u 1 = x := by simp [u, q, mul_div_cancel₀ _ hy.ne']
  by_contra! he
  have hf' (n) : f (u n) < f (u (n + 1)) := by
    induction n with
    | zero =>
      rw [Nat.zero_add, hu1]
      simpa [u] using he
    | succ n ih =>
      have hs := hc _ (hu n) (hu' n) _ (hu (n+2)) (hu' (n+2)) _
        (hu (n+1)) (by dsimp [u]; rw [pow_succ, pow_add]; ring)
      by_contra! hle
      have hp := (hf n).trans_lt ih
      rw [pow_two] at hs
      exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ih hle (hf _) hp).not_ge hs
  have hm : Monotone (fun n => f (u n)) := monotone_nat_of_le_succ fun n => (hf' n).le
  have hle : f x ≤ 0 := by
    rw [← hu1]
    exact ge_of_tendsto (hl.comp htu) (Eventually.mono (eventually_ge_atTop 1)
      fun _ h => hm h)
  exact ((hn _ hy hy').trans_lt he).not_ge hle

/-- A decrease at any two widths would force growth on the corresponding
infinite geometric ladder. Apply this to the profile times each positive
power, then let the power tend to zero. -/
theorem GeometricConvex.monotone (hc : GeometricConvex f)
    (hn : ∀ r : ℝ, 0 < r → r < 1 → 0 ≤ f r) (hb : Subpower f) :
    MonotoneOn f (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have ht (r : ℝ) (hr : 0 < r) :
      Tendsto (fun ε : ℝ => r ^ ε * f r) (𝓝[>] 0) (𝓝 (f r)) := by
    simpa only [Real.rpow_zero, one_mul] using
      (((Real.continuous_const_rpow hr.ne').tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const (f r)
  apply le_of_tendsto_of_tendsto (ht x hx.1) (ht y hy.1)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hc.mul_power ε).monotone_of_zero
    (fun r hr hr' => mul_nonneg (Real.rpow_nonneg hr.le _) (hn r hr hr')) (hb ε hε) hx hy hxy

theorem GeometricConvex.limit (hc : GeometricConvex f)
    (hn : ∀ r : ℝ, 0 < r → r < 1 → 0 ≤ f r) (hb : Subpower f) :
    Tendsto f (𝓝[>] 0) (𝓝 (sInf (f '' Set.Ioo 0 1))) := by
  have hm := hc.monotone hn hb
  have hs : BddBelow (f '' Set.Ioo 0 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
    exact hn r hr hr'
  have he : (f '' Set.Ioo 0 1).Nonempty := (Set.nonempty_Ioo.mpr zero_lt_one).image _
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with r hr hr'
    exact ha.trans_le (csInf_le hs ⟨r, ⟨hr, hr'⟩, rfl⟩)
  · intro a ha
    obtain ⟨_, ⟨x, hx, rfl⟩, hxa⟩ := exists_lt_of_csInf_lt he ha
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hx.1)] with r hr hr'
    exact (hm ⟨hr, hr'.trans hx.2⟩ hx hr'.le).trans_lt hxa

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

theorem geometric_profile (hc : G.IsConformal (fun _ => Δ)) (A : Tensor) (B : ℝ) :
    GeometricConvex (fun r => profile G Δ B A A (r ^ 2)) := by
  intro x hx hx' y hy hy' z _ hz
  dsimp only
  rw [hz, mul_comm x y]
  exact profile_logConvex hc A B hx hx' hy hy'

theorem limit_profile (hc : G.IsConformal (fun _ => Δ)) (A : Tensor) (B : ℝ)
    (hb : Subpower (fun r => profile G Δ B A A (r ^ 2))) :
    ∃ c : ℝ, Tendsto (profile G Δ B A A) (𝓝[>] 0) (𝓝 c) := by
  have ht := (geometric_profile hc A B).limit (fun _ hr hr' =>
    profile_nonneg hc A B hr hr') hb
  have hsq : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr using Real.sqrt_pos_of_pos hr
  refine ⟨_, (ht.comp hsq).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply, Real.sq_sqrt (show 0 < r from hr).le]

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
