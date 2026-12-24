module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Radial
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Weight

/-! The flux of a function through spheres of varying radii, for any direction
of the internal space. A family closed under the derivative in this direction is
a series of open paths, with the radii in place of the amplitudes. This replaces
the expansion in continuity/scalar-variance/transport.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory LeeYang
open FixedCenter.Large.Response (scale slope continuous_scale continuous_slope)
open FixedCenter.Large.Wick (sweep path path_unique)
open PhaseDiagram.Length (pole)
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {g : (V → SpinSpace N) → ℝ}

omit [DecidableEq V] in
theorem integrable_prior {F : (V → Spin N) → ℝ} (hF : Continuous F) : Integrable F (prior V N) :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem sum_pole (v : SpinSpace N) : ∑ a, v a • pole a = v := by
  ext l
  simp [PhaseDiagram.Length.pole_apply]

/-- The flux identity in any direction. -/
theorem flux_direction (hN : 2 ≤ N.val) (hg : ContDiff ℝ 1 g) (v : SpinSpace N) (r : V → ℝ) (i : V)
    (z : ℝ) : z^(N.val - 1) * ∫ σ, ⟪v, (σ i).val⟫_ℝ * g (scale (update r i z) σ) ∂prior V N =
      ∫ s in (0:ℝ)..z, s^(N.val - 1) *
        ∫ σ, slope g (scale (update r i s) σ) i v ∂prior V N := by
  have hs (s : ℝ) : Continuous fun σ : V → Spin N => scale (update r i s) σ :=
    continuous_scale.comp (continuous_const.prodMk continuous_id)
  have hx (a : Fin N) : Continuous fun σ : V → Spin N => (σ i).val a :=
    (EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))
  have h1 : ∫ σ, ⟪v, (σ i).val⟫_ℝ * g (scale (update r i z) σ) ∂prior V N =
      ∑ a, v a * ∫ σ, (σ i).val a * g (scale (update r i z) σ) ∂prior V N := by
    simp only [← integral_const_mul]
    refine Eq.trans ?_ (integral_finsetSum _ fun a _ => integrable_prior
      (continuous_const.mul ((hx a).mul (hg.continuous.comp (hs z)))))
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 (s : ℝ) : ∫ σ, slope g (scale (update r i s) σ) i v ∂prior V N =
      ∑ a, v a * ∫ σ, slope g (scale (update r i s) σ) i (pole a) ∂prior V N := by
    simp only [← integral_const_mul]
    refine Eq.trans ?_ (integral_finsetSum _ fun a _ => integrable_prior
      (continuous_const.mul ((continuous_slope hg i (pole a)).comp (hs s))))
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    have h := congrArg (slope g (scale (update r i s) σ) i) (sum_pole v)
    rw [map_sum] at h
    exact h.symm.trans (Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul])
  have hc (a : Fin N) : Continuous fun s : ℝ =>
      ∫ σ, slope g (scale (update r i s) σ) i (pole a) ∂prior V N := by
    have := continuous_parametric_integral_of_continuous (μ := prior V N) (s := Set.univ)
      (f := fun s σ => slope g (scale (update r i s) σ) i (pole a))
      ((continuous_slope hg i (pole a)).comp (continuous_scale.comp
        (((continuous_const (y := r)).update i continuous_fst).prodMk continuous_snd)))
        isCompact_univ
    simpa only [Measure.restrict_univ] using this
  simp only [h1, h2, Finset.mul_sum]
  refine Eq.trans ?_ (intervalIntegral.integral_finsetSum fun a _ => (((continuous_pow _).mul
    (continuous_const.mul (hc a))).intervalIntegrable _ _)).symm
  refine Finset.sum_congr rfl fun a _ => ?_
  have h3 := FixedCenter.Large.Response.flux hN hg r i a z
  rw [mul_left_comm, h3, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => mul_left_comm _ _ _

/-- The volume factor of the radii. -/
def tone (N : ℕ+) (r : V → ℝ) : ℝ := ∏ k, r k^(N.val - 1)

/-- The average of a function over the spheres of radii `r`, with the volume factor. -/
def shellMean (f : (V → SpinSpace N) → ℝ) (r : V → ℝ) : ℝ :=
  tone N r * ∫ σ, f (scale r σ) ∂prior V N

omit [DecidableEq V] in
theorem continuous_shellMean {f : (V → SpinSpace N) → ℝ} (hf : Continuous f) :
    Continuous (shellMean f) := by
  have h := continuous_parametric_integral_of_continuous (μ := prior V N) (s := Set.univ)
    (f := fun (r : V → ℝ) σ => f (scale r σ)) (hf.comp continuous_scale) isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact (continuous_finsetProd _ fun k _ => (continuous_apply k).pow _).mul h

theorem tone_update (r : V → ℝ) (i : V) (s : ℝ) :
    tone N (update r i s) = (∏ k ∈ Finset.univ.erase i, r k^(N.val - 1)) * s^(N.val - 1) := by
  rw [tone, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)]

/-- The averages of a family which is closed under the derivative in the
direction `v` are open paths in the radii. -/
theorem shellMean_eq_path (hN : 2 ≤ N.val) {J : V → V → ℝ} (v : SpinSpace N)
    {g f : V → (V → SpinSpace N) → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i)) (hf : ∀ i, Continuous (f i))
    (h : ∀ i x, slope (g i) x i v = f i x + ∑ k, J i k * (⟪v, x k⟫_ℝ * g k x)) (i : V) :
    shellMean (fun x => ⟪v, x i⟫_ℝ * g i x) = path J (fun i => shellMean (f i)) i := by
  have cg (i : V) : Continuous fun x : V → SpinSpace N => ⟪v, x i⟫_ℝ * g i x :=
    (continuous_const.inner (𝕜 := ℝ) (continuous_apply i)).mul (hg i).continuous
  refine path_unique (f := fun i => shellMean fun x => ⟪v, x i⟫_ℝ * g i x)
    (fun i => continuous_shellMean (hf i)) (fun i => continuous_shellMean (cg i)) (fun i => ?_) i
  funext r
  have h1 := flux_direction hN (hg i) v r i (r i)
  rw [update_eq_self] at h1
  let c := ∏ k ∈ Finset.univ.erase i, r k^(N.val - 1)
  have h2 : tone N r = c * r i^(N.val - 1) := by simpa using tone_update (N := N) r i (r i)
  have h3 : shellMean (fun x => ⟪v, x i⟫_ℝ * g i x) r =
      r i * (c * (r i^(N.val - 1) * ∫ σ, ⟪v, (σ i).val⟫_ℝ * g i (scale r σ) ∂prior V N)) := by
    have : ∫ σ, ⟪v, scale r σ i⟫_ℝ * g i (scale r σ) ∂prior V N =
        r i * ∫ σ, ⟪v, (σ i).val⟫_ℝ * g i (scale r σ) ∂prior V N := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
      simp only [scale, real_inner_smul_right]
      ring
    rw [shellMean, this, h2]
    ring
  rw [h3, h1, sweep, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hs : Continuous fun σ : V → Spin N => scale (update r i s) σ :=
    continuous_scale.comp (continuous_const.prodMk continuous_id)
  have h4 : ∫ σ, slope (g i) (scale (update r i s) σ) i v ∂prior V N =
      ∫ σ, f i (scale (update r i s) σ) ∂prior V N + ∑ k, J i k *
        ∫ σ, ⟪v, scale (update r i s) σ k⟫_ℝ * g k (scale (update r i s) σ) ∂prior V N := by
    simp only [h, ← integral_const_mul]
    have q (k : V) : Integrable (fun σ : V → Spin N => J i k *
        (⟪v, scale (update r i s) σ k⟫_ℝ * g k (scale (update r i s) σ))) (prior V N) :=
      integrable_prior (continuous_const.mul ((cg k).comp hs))
    rw [← integral_finsetSum _ fun k _ => q k]
    exact integral_add (integrable_prior ((hf i).comp hs)) (integrable_finsetSum _ fun k _ => q k)
  rw [h4]
  simp only [shellMean, tone_update, mul_add, Finset.mul_sum]
  refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun k _ => by ring)

omit [DecidableEq V] in
/-- At unit radii the shells are the original spheres. -/
theorem shellMean_one (f : (V → SpinSpace N) → ℝ) :
    shellMean f 1 = ∫ σ, f (fun i => (σ i).val) ∂prior V N := by
  have h (σ : V → Spin N) : scale 1 σ = fun i => (σ i).val := funext fun i => by simp [scale]
  simp [shellMean, tone, h]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
