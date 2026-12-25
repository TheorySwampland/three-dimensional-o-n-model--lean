module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Divide
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Equation

/-! The equations of the observed tables for the exact third order corrections, when the
signal is a small reading `u` of the configuration plus a drift `v` which need not be small: one
column with a reading, positive/single.md (5), and the pairs of columns under the larger density,
positive/companion.md (3). The step of the drift is kept exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record Known sign Same)

variable {J : Type} [Fintype J] [DecidableEq J] {A : ℝ}

namespace Walk

/-- The strength of the report `k`. -/
def strength {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K) (k : Fin K)
    (ξ : Record K) : ℝ := kick (sign (ξ k)) (T.drift k ξ)

section Size

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F G : Ω → ℝ} {w : Ω → ℝ} {z : ℝ}

theorem abs_ratio_le (h0 : ∀ ω, 0 ≤ w ω) (hz : 0 ≤ z) (F : Ω → ℝ) :
    |(∫ ω, w ω * F ω ∂μ) / z| ≤ (∫ ω, w ω * |F ω| ∂μ) / z := by
  rw [abs_div, abs_of_nonneg hz]
  refine div_le_div_of_nonneg_right ((abs_integral_le_integral_abs).trans_eq ?_) hz
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only [abs_mul, abs_of_nonneg (h0 ω)])

theorem ratio_add (hw : Integrable w μ) (hF : Tame μ F) (hG : Tame μ G) (z : ℝ) :
    (∫ ω, w ω * (F ω + G ω) ∂μ) / z = (∫ ω, w ω * F ω ∂μ) / z + (∫ ω, w ω * G ω ∂μ) / z := by
  rw [← add_div, ← integral_add (hF.integrable hw) (hG.integrable hw)]
  simp only [mul_add]

omit [Fintype J] [DecidableEq J] in
theorem moments_add (hw : Integrable w μ) (hF : Tame μ F) (hG : Tame μ G) {f : J → Ω → ℝ}
    (hf : ∀ i, Tame μ (f i)) (z : ℝ) :
    moments (fun G => (∫ ω, w ω * G ω ∂μ) / z) (fun ω => F ω + G ω) f =
      moments (fun G => (∫ ω, w ω * G ω ∂μ) / z) F f +
        moments (fun G => (∫ ω, w ω * G ω ∂μ) / z) G f := by
  ext B
  rw [Series.add_apply]
  refine Eq.trans ?_ (ratio_add hw (hF.mul (Tame.prod B hf)) (hG.mul (Tame.prod B hf)) z)
  simp only [moments, add_mul]

end Size

/-- The equation of a column. -/
theorem column_observe (p : Finset J → Prop) [DecidablePred p] (hp : Hereditary p) (hA : 1 ≤ A) :
    ∃ C, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {u v F : Ω → ℝ} {f : J → Ω → ℝ} {g : ℝ} (k : Fin K) (ξ : Record K), Tame μ u → Tame μ v →
        (∀ ω, T.signal k ξ ω = u ω + v ω) → (∀ ω, |u ω| ≤ g) → g ≤ 1 → Tame μ F → (∀ ω, |F ω| ≤ 1) →
          (∀ i, Tame μ (f i)) → (∀ i ω, |f i ω| ≤ A) → T.mass k.val ξ ≠ 0 →
            T.mass (k.val+1) ξ ≠ 0 → |T.drift k ξ| ≤ 1/2 →
          let E := T.mean k.val ξ
          let M := moments E (fun _ => 1) f
          let N := moments E F f
          let Nu := moments E (fun ω => u ω * F ω) f
          let Nv := moments E (fun ω => v ω * F ω) f
          let Mu := moments E u f
          let Mv := moments E v f
          ell (T.column p F f (k.val+1) ξ - restStep p (T.strength k ξ) (E v) M Mv N Nv -
            (const (T.strength k ξ) * (additive p (E u) M N Nu -
              cut p (slope (E u) M Mu) * T.column p F f k.val ξ) -
              (driftOf p (slope (T.drift k ξ) M (Mu+Mv)) (T.column p F f k.val ξ)
                  (additive p (T.drift k ξ) M N (Nu+Nv)) -
                driftOf p (slope (E v) M Mv) (T.column p F f k.val ξ)
                  (additive p (E v) M N Nv)))) ≤ C * (g * (g + E fun ω => |v ω|)^2) := by
  let C₁ : ℝ := Fintype.card (Finset J) * A ^ Fintype.card J
  have hC₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Fintype.card_pos) (one_le_pow₀ hA)
  obtain ⟨C,hC,h⟩ := divided_step p hp hC₁
  refine ⟨2*C, by positivity, fun {Ω _ μ K} T {u v F f g} k ξ hu hv hr hug hg hF hF1 hf hfA hm hm'
    hd => ?_⟩
  intro E M N Nu Nv Mu Mv
  have hw := T.density_integrable k.val ξ
  have h0 := T.density_nonneg k.val ξ
  have hz := T.mass_nonneg k.val ξ
  have h1 : E (fun _ => 1) = 1 := mean_one hm
  have hC0 : 0 ≤ C₁ := by linarith
  have hsize {G : Ω → ℝ} (hG : Tame μ G) : ell (moments E G f) ≤ C₁ * E fun ω => |G ω| :=
    mean_abs_le hA hG hf hfA hw h0 hz
  have hle {G : Ω → ℝ} (hG : Tame μ G) {t : ℝ} (ht : ∀ ω, |G ω| ≤ t) : (E fun ω => |G ω|) ≤ t := by
    refine (ratio_mono hw h0 hz hG.abs (Tame.const t) ht).trans_eq ?_
    have h2 : (∫ ω, T.density k.val ξ ω ∂μ) / T.mass k.val ξ = 1 := div_self hm
    rw [integral_mul_const, mul_div_right_comm, h2, one_mul]
  have hEu : (E fun ω => |u ω|) ≤ g := hle hu hug
  have hEv : (E fun ω => |v ω|) ≤ 2 := hle hv fun ω => by
    have h2 : v ω = T.signal k ξ ω - u ω := by rw [hr]; ring
    rw [h2]
    exact (abs_sub _ _).trans (by linarith [T.signal_le k ξ ω, hug ω])
  have hmono {G : Ω → ℝ} (hG : Tame μ G) : (E fun ω => |G ω * F ω|) ≤ E fun ω => |G ω| := by
    refine ratio_mono hw h0 hz (hG.mul hF).abs hG.abs fun ω => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hF1 ω)
  have hdr : T.drift k ξ = E u + E v := by
    rw [drift, show T.signal k ξ = fun ω => u ω + v ω from funext hr]
    exact ratio_add hw hu hv _
  have hy : sign (ξ k) ^ 2 = 1 := by rw [sq, Report.sign_mul_self]
  have hg0 : 0 ≤ g := (abs_nonneg _).trans ((abs_ratio_le h0 hz u).trans hEu)
  have hv0 : 0 ≤ E fun ω => |v ω| := (abs_nonneg _).trans (abs_ratio_le h0 hz v)
  rw [hdr] at hd
  have hM1 : ell M ≤ C₁ := by
    refine (hsize (Tame.const 1)).trans_eq ?_
    simp only [abs_one, h1, mul_one]
  have hN1 : ell N ≤ C₁ * 1 := (hsize hF).trans (mul_le_mul_of_nonneg_left (hle hF hF1) hC0)
  have hstep := h (M := M) (Mu := Mu) (Mv := Mv) (N := N) (Nu := Nu) (Nv := Nv) (n := 1) (g := g)
    (a := E fun ω => |v ω|) hy ((moments_empty _ _ _).trans h1) (moments_empty _ _ _)
    (moments_empty _ _ _) ((abs_ratio_le h0 hz u).trans hEu) (abs_ratio_le h0 hz v) hd hg hEv hM1
    ((hsize hu).trans (mul_le_mul_of_nonneg_left hEu hC0)) (hsize hv) hN1
    ((hsize (hu.mul hF)).trans (mul_le_mul_of_nonneg_left
      (((hmono hu).trans hEu).trans (by linarith)) hC0))
    ((hsize (hv.mul hF)).trans (mul_le_mul_of_nonneg_left
      ((hmono hv).trans (by linarith)) hC0)) zero_le_one
  have h7 := moments_succ (T := T) k hm hm' (Tame.const 1) hf
  have h8 := moments_succ (T := T) k hm hm' hF hf
  have h9 : moments E (fun ω => T.signal k ξ ω * 1) f = Mu + Mv := by
    simp only [mul_one, hr]
    exact moments_add hw hu hv hf _
  have h10 : moments E (fun ω => T.signal k ξ ω * F ω) f = Nu + Nv := by
    simp only [hr, add_mul]
    exact moments_add hw (hu.mul hF) (hv.mul hF) hf _
  rw [h9, hdr] at h7
  rw [h10, hdr] at h8
  rw [column, h7, h8, strength, hdr]
  exact hstep.trans_eq (by ring)

/-- The equation of the pairs of columns under the larger density. Its signal has no drift. The
lost part is a positive functional of the corrected tables. -/
theorem double_observe (p : Finset J → Prop) [DecidablePred p] (hp : Hereditary p) (hA : 1 ≤ A) :
    ∃ C, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {u v : Ω → ℝ} {f : J → Ω → ℝ} {g : ℝ} (k : Fin K) (ξ : Record K), Tame μ u → Tame μ v →
        (∀ ω, T.signal k ξ ω = u ω + v ω) → (∀ ω, T.raw k ξ ω = u ω) → (∀ ω, |u ω| ≤ g) → g ≤ 1 →
          (∀ i, Tame μ (f i)) → (∀ i ω, |f i ω| ≤ A) → T.mass k.val ξ ≠ 0 →
            T.mass (k.val+1) ξ ≠ 0 → |T.drift k ξ| ≤ 1/2 →
          let E := T.mean k.val ξ
          let M := moments E (fun _ => 1) f
          let N := moments (T.wide k.val ξ) (fun _ => 1) f
          let Nu := moments (T.wide k.val ξ) u f
          let Mu := moments E u f
          let Mv := moments E v f
          let Γ := T.double p (fun _ => 1) f k.val ξ
          ell (T.double p (fun _ => 1) f (k.val+1) ξ +
              corrected p (moments (T.mean (k.val+1) ξ) (fun _ => 1) f)
                (moments (T.lost k ξ) (fun _ => 1) f) -
              factor p (T.strength k ξ) (slope (E v) M Mv) *
                (Γ - const (T.strength k ξ * E v) * Γ) -
            (const (T.strength k ξ) * (additive p (E u) M N Nu - cut p (slope (E u) M Mu) * Γ) -
              (driftOf p (slope (T.drift k ξ) M (Mu+Mv)) Γ (additive p (T.drift k ξ) M N Nu) -
                driftOf p (slope (E v) M Mv) Γ (-(const (E v) * Γ))))) ≤
            C * (g * (g + E fun ω => |v ω|)^2 * (1 + T.wide k.val ξ fun _ => 1)) := by
  let C₁ : ℝ := Fintype.card (Finset J) * A ^ Fintype.card J
  have hC₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Fintype.card_pos) (one_le_pow₀ hA)
  obtain ⟨C,hC,h⟩ := divided_step p hp hC₁
  refine ⟨C, hC, fun {Ω _ μ K} T {u v f g} k ξ hu hv hr hr' hug hg hf hfA hm hm' hd => ?_⟩
  intro E M N Nu Mu Mv Γ
  have hw := T.density_integrable k.val ξ
  have h0 := T.density_nonneg k.val ξ
  have hw' := T.shadow_integrable k.val ξ
  have h0' := T.shadow_nonneg k.val ξ
  have hz := T.mass_nonneg k.val ξ
  have h1 : E (fun _ => 1) = 1 := mean_one hm
  have hC0 : 0 ≤ C₁ := by linarith
  have hsize {G : Ω → ℝ} (hG : Tame μ G) : ell (moments E G f) ≤ C₁ * E fun ω => |G ω| :=
    mean_abs_le hA hG hf hfA hw h0 hz
  have hle {G : Ω → ℝ} (hG : Tame μ G) {t : ℝ} (ht : ∀ ω, |G ω| ≤ t) : (E fun ω => |G ω|) ≤ t := by
    refine (ratio_mono hw h0 hz hG.abs (Tame.const t) ht).trans_eq ?_
    have h2 : (∫ ω, T.density k.val ξ ω ∂μ) / T.mass k.val ξ = 1 := div_self hm
    rw [integral_mul_const, mul_div_right_comm, h2, one_mul]
  have hEu : (E fun ω => |u ω|) ≤ g := hle hu hug
  have hEv : (E fun ω => |v ω|) ≤ 2 := hle hv fun ω => by
    have h2 : v ω = T.signal k ξ ω - u ω := by rw [hr]; ring
    rw [h2]
    exact (abs_sub _ _).trans (by linarith [T.signal_le k ξ ω, hug ω])
  have hdr : T.drift k ξ = E u + E v := by
    rw [drift, show T.signal k ξ = fun ω => u ω + v ω from funext hr]
    exact ratio_add hw hu hv _
  have hy : sign (ξ k) ^ 2 = 1 := by rw [sq, Report.sign_mul_self]
  have hg0 : 0 ≤ g := (abs_nonneg _).trans ((abs_ratio_le h0 hz u).trans hEu)
  have hv0 : 0 ≤ E fun ω => |v ω| := (abs_nonneg _).trans (abs_ratio_le h0 hz v)
  rw [hdr] at hd
  have hn : 0 ≤ T.wide k.val ξ fun _ => 1 :=
    div_nonneg (integral_nonneg fun ω => mul_nonneg (h0' ω) zero_le_one) hz
  have hM1 : ell M ≤ C₁ := by
    refine (hsize (Tame.const 1)).trans_eq ?_
    simp only [abs_one, h1, mul_one]
  have hN1 : ell N ≤ C₁ * T.wide k.val ξ fun _ => 1 := by
    have h := mean_abs_le hA (Tame.const 1) hf hfA hw' h0' hz
    simp only [abs_one] at h
    exact h
  have hNu : ell Nu ≤ C₁ * (g * (1 + T.wide k.val ξ fun _ => 1)) := by
    refine (mean_abs_le hA hu hf hfA hw' h0' hz).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    refine (ratio_mono hw' h0' hz hu.abs (Tame.const g) hug).trans ?_
    have h2 : (∫ ω, T.shadow k.val ξ ω * g ∂μ) / T.mass k.val ξ =
        g * T.wide k.val ξ fun _ => 1 := by
      simp only [wide, mul_one]
      rw [integral_mul_const]; ring
    rw [h2]
    linarith
  have hstep := h (M := M) (Mu := Mu) (Mv := Mv) (N := N) (Nu := Nu) (Nv := 0) (g := g)
    (a := E fun ω => |v ω|) hy ((moments_empty _ _ _).trans h1) (moments_empty _ _ _)
    (moments_empty _ _ _) ((abs_ratio_le h0 hz u).trans hEu) (abs_ratio_le h0 hz v) hd hg hEv hM1
    ((hsize hu).trans (mul_le_mul_of_nonneg_left hEu hC0)) (hsize hv) hN1 hNu
    (by rw [ell_zero]; positivity) hn
  have h7 := moments_succ (T := T) k hm hm' (Tame.const 1) hf
  have h8 := moments_wide_succ (T := T) k hm hm' (Tame.const 1) hf
  have h9 : moments E (fun ω => T.signal k ξ ω * 1) f = Mu + Mv := by
    simp only [mul_one, hr]
    exact moments_add hw hu hv hf _
  have h10 : moments (T.wide k.val ξ) (fun ω => T.raw k ξ ω * 1) f = Nu + 0 := by
    simp only [mul_one, hr', add_zero]
    rfl
  rw [h9, hdr] at h7
  rw [h10, hdr] at h8
  have h11 : additive p (E v) M N 0 = -(const (E v) * Γ) := by
    simp only [additive, corrected, mul_zero, zero_sub, Γ, double, M, N, E]
  dsimp only at hstep
  rw [add_zero, restStep, h11] at hstep
  have h12 : corrected p M N + const (kick (sign (ξ k)) (E u + E v)) * -(const (E v) * Γ) =
      Γ - const (kick (sign (ξ k)) (E u + E v) * E v) * Γ := by
    rw [map_mul]
    change Γ + _ = _
    ring
  rw [h12] at hstep
  rw [double, h7, h8, corrected_sub, sub_add_cancel, strength, hdr, add_zero]
  exact hstep

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
