module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Chess
public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Mirror
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Split

/-! The curvature at a transverse frequency is at most the pressure increase
of a constant rotation, up to the bonds between the cells of a chess board of
signs. This holds for one plane and any number of components,
continuity/pressure-reverse.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open Filter FixedCenter.Large FixedCenter.Large.Charge LeeYang
open FixedCenter.Large.Spectrum (timeTable)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {M q : ℕ} [NeZero M] {η : ℝ}

/-- The layer norm of the chess board of rotations. -/
theorem log_level_chess (hβ : 0 ≤ β) (hij : i ≠ j) (hq : 0 < q) (hM : 2 * q ∣ M) (hη : η ≠ 0) :
    Real.log (level β (fun _ => (plane hij).turn) (fun x : ZMod M × ZMod M => chess q x * η)
      (sectionPotential N β M)) ≤ Real.log (sectionLevel β hij M 0) +
        η ^ 2 / 2 * M ^ 2 * rate β i j M η + 4 * β * M ^ 2 / q := by
  have h := level_sign_le (N := N) hβ hij (chess_cases (q := q) (M := M)) η
    (fun e : (ZMod M × ZMod M) × Fin 2 => e.1) (sectionTarget M)
  have hs := mul_le_mul_of_nonneg_left (sum_opposite (M := M) hq hM) (by positivity : 0 ≤ 2 * β)
  have hl := Real.log_le_log (level_pos hβ _ _ _) h
  rw [Real.log_mul (Real.exp_pos _).ne' (level_pos hβ _ _ _).ne', Real.log_exp] at hl
  have he := log_sectionLevel hβ hij M hη
  change Real.log (level β (fun _ => (plane hij).turn) (fun _ => η) (sectionPotential N β M)) = _
    at he
  change _ ≤ _ + Real.log (level β (fun _ => (plane hij).turn) (fun _ => η)
    (sectionPotential N β M)) at hl
  rw [he] at hl
  refine hl.trans ?_
  have h3 : 2 * β * (2 * M ^ 2 / q) = 4 * β * M ^ 2 / q := by ring
  rw [h3] at hs
  linarith only [hs]

/-- The curvature at one transverse frequency on a prism of finite length. -/
theorem stiffness_le_rate_add (hβ : 0 ≤ β) (hij : i ≠ j) (hq : 2 ≤ q) (hM : 2 * q ∣ M)
    (hη : η ≠ 0) : ∃ C : ℝ, ∀ m : ℕ, stiffness β i j (m + 2) M q ≤
      rate β i j M η + 8 * β / (q * η ^ 2) + C / (m + 2) := by
  let g (x : ZMod M × ZMod M) : ℝ := chess q x * η
  let T : ZMod M × ZMod M → Turn N := fun _ => (plane hij).turn
  let W := sectionPotential N β M
  let L := Real.log (level β T g W)
  let c := Real.log (cycle (prior (ZMod M × ZMod M) N) (layerKernel β T g W) 0)
  have hM0 : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hη2 : 0 < η ^ 2 := by positivity
  refine ⟨2 * (c - 2 * L) / (M ^ 2 * η ^ 2), fun m => ?_⟩
  have hm : (0:ℝ) < (m:ℝ) + 2 := by positivity
  have h1 := antiperiodic_curvature (n := m + 2) (i := i) (j := j) hβ hq hM g
    (fun x => by simp only [g, (chess_shift (by omega) hM x).1, neg_mul])
    (fun x => by simp only [g, (chess_shift (by omega) hM x).2, neg_mul])
  have h2 := Plane.torusCurvature_le_gain hβ hij (prismMap (m + 2) M) (lateralTable g)
  rw [torusGain_prism hβ hij M m g] at h2
  have h3 := log_cycle_le hβ T g W m
  have h4 := log_cycle_ge hβ T 0 W m
  have h5 := log_level_chess (N := N) hβ hij (by omega : 0 < q) hM hη
  have hs : ∑ x, g x ^ 2 = M ^ 2 * η ^ 2 := by
    simp only [g, mul_pow, chess_sq, one_mul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  rw [hs] at h1
  push_cast at h1
  change torusCurvature β (prismMap (m + 2) M) i j (timeTable fun x : FixedCenter.Large.Spectrum.Prism
    (m + 2) M => g x.2) / 2 ≤ _ at h2
  change L ≤ Real.log (level β T 0 W) + _ + _ at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hm.le
  have hk : 0 < ((m:ℝ) + 2) * (M ^ 2 * η ^ 2) := by positivity
  refine le_of_mul_le_mul_right ?_ hk
  have he : (rate β i j M η + 8 * β / (q * η ^ 2) + 2 * (c - 2 * L) / (M ^ 2 * η ^ 2) / (m + 2)) *
      (((m:ℝ) + 2) * (M ^ 2 * η ^ 2)) = 2 * (((m:ℝ) + 2) * (η ^ 2 / 2 * M ^ 2 * rate β i j M η +
        4 * β * M ^ 2 / q) + (c - 2 * L)) := by
    field_simp
    ring
  rw [he]
  linarith only [h1, h2, h3, h4, h6]

theorem eventually_stiffness_le_rate (hβ : 0 ≤ β) (hij : i ≠ j) (hq : 2 ≤ q) (hM : 2 * q ∣ M)
    (hη : η ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop,
      stiffness β i j (side m) M q ≤ rate β i j M η + 8 * β / (q * η ^ 2) + ε := by
  obtain ⟨C, hC⟩ := stiffness_le_rate_add (N := N) hβ hij hq hM hη
  have ht : Tendsto (fun m => C / (((side m - 2 : ℕ) : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat 2).comp tendsto_side)))
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with m hm
  have hs (n : ℕ) (hn : NeZero n) (k : ℕ) (he : n = k + 2) :
      stiffness β i j n M q = stiffness β i j (k + 2) M q := by
    subst he
    rfl
  have hk : side m = side m - 2 + 2 := by
    have := Nat.factorial_pos m
    unfold side
    omega
  rw [hs _ _ _ hk]
  linarith only [hC (side m - 2), hm]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
