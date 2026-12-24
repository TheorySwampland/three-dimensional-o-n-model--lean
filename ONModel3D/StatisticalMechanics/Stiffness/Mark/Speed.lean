module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Correlate
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Identity
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The mean speed of the transport of one local field,
continuity/scalar-variance/transport.md, (8). The speed multiplied by the length
of the projection is bounded by the two-point function of the empty axis. The
constant depends only on the total coupling and the field at the site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory Set
open LeeYang (prior mean partition)
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {ℓ r d ρ h f : V → ℝ} {α : ℝ}

/-- The estimate in the angle at one site. -/
theorem integral_site_le (hs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) (hd : ∀ i, 0 ≤ d i)
    (i : V) {R : ℝ} (hR : R ∈ Icc (0:ℝ) 1) (a : V → ℝ) {b : V → ℝ} (hb : ∀ j, |b j| ≤ 1) :
    ∫ s, marked J ℓ d i (update a i (R * Real.cos s)) *
        mass J r (update b i (R * Real.sin s)) ∂quarter ≤
      Real.pi / 2 * Real.exp (strain J r i) * ∫ s, Real.cos s *
        (marked J ℓ d i (update a i (R * Real.cos s)) *
          mass J r (update b i (R * Real.sin s))) ∂quarter := by
  have hπ := Real.pi_pos
  let g (s : ℝ) := marked J ℓ d i (update a i (R * Real.cos s))
  let z (s : ℝ) := mass J r (update b i (R * Real.sin s))
  have cg : Continuous g := (continuous_marked i).comp ((continuous_const (y := a)).update i
    (continuous_const.mul Real.continuous_cos))
  have cz : Continuous z := continuous_mass.comp ((continuous_const (y := b)).update i
    (continuous_const.mul Real.continuous_sin))
  have hi {F : ℝ → ℝ} (hF : Continuous F) : Integrable F quarter := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hF.continuousOn (s := Icc 0 (Real.pi / 2)))
    refine Integrable.of_bound hF.aestronglyMeasurable C ?_
    filter_upwards [ae_quarter] with t ht using hC t ht
  have hcos {s : ℝ} (h : s ∈ Icc 0 (Real.pi / 2)) : 0 ≤ Real.cos s :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1], h.2⟩
  have hsin {s : ℝ} (h : s ∈ Icc 0 (Real.pi / 2)) : R * Real.sin s ∈ Icc (0:ℝ) 1 := by
    have h1 : 0 ≤ Real.sin s := Real.sin_nonneg_of_mem_Icc ⟨h.1, by linarith [h.2]⟩
    exact ⟨mul_nonneg hR.1 h1, (mul_le_of_le_one_left h1 hR.2).trans (Real.sin_le_one s)⟩
  have hg {s : ℝ} (h : s ∈ Icc 0 (Real.pi / 2)) : 0 ≤ g s :=
    marked_nonneg hJ hd (by rw [update_self]; exact mul_nonneg hR.1 (hcos h))
  have ha : AntitoneOn g (Icc 0 (Real.pi / 2)) := fun s h s' h' hss =>
    marked_monotone hJ hd i a (mul_le_mul_of_nonneg_left (Real.strictAntiOn_cos.antitoneOn
      ⟨h.1, by linarith [h.2]⟩ ⟨h'.1, by linarith [h'.2]⟩ hss) hR.1)
  obtain ⟨o, ho, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by positivity : (0:ℝ) ≤ Real.pi / 2)) cz.continuousOn
  have hz : 0 < z o := mass_pos _
  let c := Real.exp (strain J r i)
  have hc : 0 < c := Real.exp_pos _
  calc ∫ s, g s * z s ∂quarter ≤ ∫ s, c * z o * g s ∂quarter := by
        refine integral_mono_ae (hi (cg.mul cz)) ((hi cg).const_mul _) ?_
        filter_upwards [ae_quarter] with s h
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (mass_le_exp hs hb i (hsin h) (hsin ho)) (hg h)
    _ = c * z o * ∫ s, g s ∂quarter := integral_const_mul _ _
    _ ≤ c * z o * (Real.pi / 2 * ∫ s, Real.cos s * g s ∂quarter) :=
        mul_le_mul_of_nonneg_left (integral_antitone_le cg ha) (by positivity)
    _ = Real.pi / 2 * c * ∫ s, z o * (Real.cos s * g s) ∂quarter := by
        rw [integral_const_mul]
        ring
    _ ≤ Real.pi / 2 * c * ∫ s, Real.cos s * (g s * z s) ∂quarter := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae
          ((hi (Real.continuous_cos.mul cg)).const_mul _)
            (hi (Real.continuous_cos.mul (cg.mul cz))) ?_) (by positivity)
        filter_upwards [ae_quarter] with s h
        rw [mul_comm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hmin h) (mul_nonneg (hcos h) (hg h))

/-- The estimate for the density of all angles. -/
theorem integral_angles_le (hs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) (hd : ∀ i, 0 ≤ d i)
    (hρ : ∀ i, ρ i ∈ Icc (0:ℝ) 1) (i : V) :
    ∫ t, ρ i * reading J ℓ d (first ρ t) i * angleWeight J ℓ r ρ t ∂angles V ≤
      ∫ t, Real.pi / 2 * Real.exp (strain J r i) * (first ρ t i * reading J ℓ d (first ρ t) i) *
        angleWeight J ℓ r ρ t ∂angles V := by
  let K := Real.pi / 2 * Real.exp (strain J r i)
  let G (t : V → ℝ) : ℝ := marked J ℓ d i (first ρ t) * mass J r (second ρ t)
  have cG : Continuous G := ((continuous_marked i).comp (continuous_first ρ)).mul
    (continuous_mass.comp (continuous_second ρ))
  have cc : Continuous fun t : V → ℝ => Real.cos (t i) :=
    Real.continuous_cos.comp (continuous_apply i)
  have h1 (t : V → ℝ) : reading J ℓ d (first ρ t) i * angleWeight J ℓ r ρ t = G t := by
    have := (mass_pos (J := J) (ℓ := ℓ) (first ρ t)).ne'
    simp only [reading, angleWeight, G]
    field_simp
  have e1 : (fun t => ρ i * reading J ℓ d (first ρ t) i * angleWeight J ℓ r ρ t) =
      fun t => ρ i * G t := funext fun t => by rw [mul_assoc, h1]
  have e2 : (fun t => K * (first ρ t i * reading J ℓ d (first ρ t) i) * angleWeight J ℓ r ρ t) =
      fun t => ρ i * (K * (Real.cos (t i) * G t)) := funext fun t => by
    rw [← h1, first]
    ring
  have i1 : Integrable G (angles V) := integrable_angles cG.continuousOn
  have i2 : Integrable (fun t => Real.cos (t i) * G t) (angles V) :=
    integrable_angles (cc.mul cG).continuousOn
  change _ ≤ ∫ t, K * (first ρ t i * reading J ℓ d (first ρ t) i) * angleWeight J ℓ r ρ t ∂angles V
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hρ i).1
  have r1 := integral_resample quarter i i1
  have r2 := integral_resample quarter i i2
  have j1 : Integrable (fun t => ∫ s, G (update t i s) ∂quarter) (angles V) :=
    ((measurePreserving_update (V := V) quarter i).integrable_comp_of_integrable i1).integral_prod_left
  have j2 : Integrable (fun t => ∫ s, Real.cos (update t i s i) * G (update t i s) ∂quarter)
      (angles V) :=
    ((measurePreserving_update (V := V) quarter i).integrable_comp_of_integrable i2).integral_prod_left
  change ∫ t, G t ∂(Measure.pi fun _ => quarter) ≤
    K * ∫ t, Real.cos (t i) * G t ∂(Measure.pi fun _ => quarter)
  rw [r1, r2, ← integral_const_mul]
  refine integral_mono_ae j1 (j2.const_mul K) ?_
  filter_upwards [ae_quadrant (V := V)] with t ht
  have hb (j : V) : |second ρ t j| ≤ 1 := by
    rw [second, abs_mul, abs_of_nonneg (hρ j).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hρ j).2).trans (Real.abs_sin_le_one _)
  have h2 := integral_site_le (ℓ := ℓ) (r := r) hs hJ hd i (hρ i) (first ρ t) hb
  simpa only [G, first_update, second_update, update_self] using h2

namespace Axes

variable (E : Axes N)

omit [Fintype V] [DecidableEq V] in
theorem first_nonneg (u : V → Spin N) {t : V → ℝ} (ht : t ∈ quadrant V) (i : V) :
    0 ≤ first (E.radii u) t i := by
  have h := mem_quadrant.mp ht i
  exact mul_nonneg (E.radii_nonneg u i)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1, Real.pi_pos], h.2⟩)

omit [Fintype V] [DecidableEq V] in
theorem second_nonneg (u : V → Spin N) {t : V → ℝ} (ht : t ∈ quadrant V) (i : V) :
    0 ≤ second (E.radii u) t i := by
  have h := mem_quadrant.mp ht i
  exact mul_nonneg (E.radii_nonneg u i)
    (Real.sin_nonneg_of_mem_Icc ⟨h.1, by linarith [h.2, Real.pi_pos]⟩)

/-- The speed `v_i(f)` of the angle at `i`. -/
def speed (J : V → V → ℝ) (H : V → SpinSpace N) (f : V → ℝ) (u : V → Spin N) (t : V → ℝ) (i : V) :
    ℝ := E.reading₁ J H (fun j => along E.p H j * f j) u t i * E.reading₂ J H (along E.q H) u t i

theorem speed_nonneg (hJ : ∀ x y, 0 ≤ J x y) (hp : ∀ i, 0 ≤ along E.p H i)
    (hq : ∀ i, 0 ≤ along E.q H i) (hf : ∀ i, 0 ≤ f i) (u : V → Spin N) {t : V → ℝ}
    (ht : t ∈ quadrant V) (i : V) : 0 ≤ E.speed J H f u t i :=
  mul_nonneg (reading_nonneg hJ (fun j => mul_nonneg (hp j) (hf j)) (E.first_nonneg u ht i))
    (reading_nonneg hJ hq (E.second_nonneg u ht i))

/-- The speed is at most the product of the two mean signs. -/
theorem speed_le (hJ : ∀ x y, 0 ≤ J x y) (hp : ∀ i, 0 ≤ along E.p H i)
    (hq : ∀ i, 0 ≤ along E.q H i) (hf : ∀ i, f i ≤ 1) (u : V → Spin N) {t : V → ℝ}
    (ht : t ∈ quadrant V) (i : V) : E.speed J H f u t i ≤
      E.reading₁ J H (along E.p H) u t i * E.reading₂ J H (along E.q H) u t i :=
  mul_le_mul_of_nonneg_right (reading_mono hJ (fun j => mul_le_of_le_one_right (hp j) (hf j))
    (E.first_nonneg u ht i)) (reading_nonneg hJ hq (E.second_nonneg u ht i))

theorem speed_le_reading (hs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y)
    (hp : ∀ i, 0 ≤ along E.p H i) (hf : ∀ i, 0 ≤ f i) (u : V → Spin N) {t : V → ℝ}
    (ht : t ∈ quadrant V) (i : V) : E.speed J H f u t i ≤
      E.reading₁ J H (fun j => along E.p H j * f j) u t i :=
  mul_le_of_le_one_right (reading_nonneg hJ (fun j => mul_nonneg (hp j) (hf j))
    (E.first_nonneg u ht i)) (reading_le_one hs hJ (fun _ => le_rfl) (E.second_nonneg u ht i))

theorem speed_le_one (hs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y)
    (hp : ∀ i, 0 ≤ along E.p H i) (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (u : V → Spin N) {t : V → ℝ} (ht : t ∈ quadrant V) (i : V) : E.speed J H f u t i ≤ 1 :=
  (E.speed_le_reading hs hJ hp hf u ht i).trans (reading_le_one hs hJ
    (fun j => mul_le_of_le_one_right (hp j) (hf' j)) (E.first_nonneg u ht i))

theorem continuous_speed (i : V) :
    Continuous fun x : (V → Spin N) × (V → ℝ) => E.speed J H f x.1 x.2 i :=
  (E.continuous_reading₁ _ i).mul (E.continuous_reading₂ _ i)

/-- The second moment of the speed is at most its mean. -/
theorem mean_sq_speed_le (hs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y)
    (hp : ∀ i, 0 ≤ along E.p H i) (hq : ∀ i, 0 ≤ along E.q H i) (hf : ∀ i, 0 ≤ f i)
    (hf' : ∀ i, f i ≤ 1) (i : V) :
    E.chartMean J H (fun u t _ _ => E.radii u i * E.speed J H f u t i ^ 2) ≤
      E.chartMean J H fun u t _ _ => E.radii u i * E.speed J H f u t i := by
  have c1 : Continuous fun x : (V → Spin N) × (V → ℝ) => E.radii x.1 i :=
    (continuous_apply i).comp (E.continuous_radii.comp continuous_fst)
  refine E.chartMean_mono (c1.mul ((E.continuous_speed i).pow 2)) (c1.mul (E.continuous_speed i))
    fun u t ht => mul_le_mul_of_nonneg_left ?_ (E.radii_nonneg u i)
  have h0 := E.speed_nonneg hJ hp hq hf u ht i
  rw [sq]
  exact mul_le_of_le_one_right h0 (E.speed_le_one hs hJ hp hf hf' u ht i)

/-- The mean speed (8), with the length of the projection as a factor. -/
theorem mean_speed_le (hs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) (hH : E.Parallel H h α)
    (hp : ∀ i, 0 ≤ along E.p H i) (hf : ∀ i, 0 ≤ f i) (i : V) :
    E.chartMean J H (fun u t _ _ => E.radii u i * E.speed J H f u t i) ≤
      Real.pi / 2 * Real.exp (strain J (along E.q H) i) * (Real.cos α * ∑ j, h j * f j *
        mean (spinAction J H) fun σ =>
          along (E.tilt α) (vectors σ) i * along (E.tilt α) (vectors σ) j) := by
  let d (j : V) : ℝ := along E.p H j * f j
  have hd (j : V) : 0 ≤ d j := mul_nonneg (hp j) (hf j)
  have c1 : Continuous fun x : (V → Spin N) × (V → ℝ) => E.radii x.1 i :=
    (continuous_apply i).comp (E.continuous_radii.comp continuous_fst)
  have c2 : Continuous fun x : (V → Spin N) × (V → ℝ) => first (E.radii x.1) x.2 i :=
    (continuous_apply i).comp E.continuous_first_radii
  have c3 := E.continuous_reading₁ (J := J) (H := H) d i
  rw [← E.mean_source hs hH f i, ← chartMean_const_mul]
  refine (E.chartMean_mono (c1.mul (E.continuous_speed i)) (c1.mul c3) fun u t ht =>
    mul_le_mul_of_nonneg_left (E.speed_le_reading hs hJ hp hf u ht i) (E.radii_nonneg u i)).trans ?_
  refine E.chartMean_le (c1.mul c3) (continuous_const.mul (c2.mul c3)) fun u => ?_
  exact integral_angles_le hs hJ hd (fun j => ⟨E.radii_nonneg u j, E.radii_le_one u j⟩) i

/-- The estimate (8) at a site where the projection has unit length. -/
theorem mean_speed_le_of_unit (hs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y)
    (hH : E.Parallel H h α) (hp : ∀ i, 0 ≤ along E.p H i) (hq : ∀ i, 0 ≤ along E.q H i)
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1) {i : V} (hu : ∀ u : V → Spin N, E.radii u i = 1) :
    0 ≤ E.chartMean J H (fun u t _ _ => E.speed J H f u t i ^ 2) ∧
      E.chartMean J H (fun u t _ _ => E.speed J H f u t i ^ 2) ≤
        E.chartMean J H (fun u t _ _ => E.speed J H f u t i) ∧
      E.chartMean J H (fun u t _ _ => E.speed J H f u t i) ≤
        Real.pi / 2 * Real.exp (strain J (along E.q H) i) * (Real.cos α * ∑ j, h j * f j *
          mean (spinAction J H) fun σ =>
            along (E.tilt α) (vectors σ) i * along (E.tilt α) (vectors σ) j) := by
  have h1 := E.mean_sq_speed_le hs hJ hp hq hf hf' i
  have h2 := E.mean_speed_le hs hJ hH hp hf i
  simp only [hu, one_mul] at h1 h2
  exact ⟨E.chartMean_nonneg ((E.continuous_speed i).pow 2) fun _ _ _ => sq_nonneg _, h1, h2⟩

/-- A spin with two components lies in the plane of the axes. -/
theorem radius_two (hN : N.val = 2) (u : Spin N) : E.radius u.val = 1 := by
  have hb : E.base u.val = 0 := by
    by_contra hne
    let w := ‖E.base u.val‖⁻¹ • E.base u.val
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have hpw : ⟪E.p, w⟫_ℝ = 0 := by rw [real_inner_smul_right, p_base, mul_zero]
    have hqw : ⟪E.q, w⟫_ℝ = 0 := by rw [real_inner_smul_right, q_base, mul_zero]
    have h : Orthonormal ℝ ![E.p, E.q, w] := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i
        exacts [E.norm_p, E.norm_q, hw]
      · fin_cases i <;> fin_cases j
        exacts [(hij rfl).elim, E.orthogonal, hpw, E.inner_qp, (hij rfl).elim, hqw,
          (real_inner_comm _ _).trans hpw, (real_inner_comm _ _).trans hqw, (hij rfl).elim]
    have := h.linearIndependent.fintype_card_le_finrank
    simp only [Fintype.card_fin, finrank_euclideanSpace, hN] at this
    omega
  have h := E.norm_sq_eq u.val
  rw [hb, norm_zero, norm_eq_of_mem_sphere] at h
  exact (pow_eq_one_iff_of_nonneg (E.radius_nonneg _) two_ne_zero).mp (by linarith only [h])

end Axes

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
