module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Local
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Reference
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Pairing
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Average

/-! Compare the two signals at the same distant window. The translated
peak is tested one dyadic step inside the final radius. Its normalization
is the true norm at the peak, even after translating the observable. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open PhaseDiagram Synchronous Direction Filter
open Determinant (Frame Vanishing)
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond (ball)
open scoped InnerProductSpace Topology

variable {F : ℕ → Frame} {J n : ℕ → ℕ} {D : ℕ → ℕ → ℝ}
    {β B c C d R : ℝ} {t : ℕ} {μ : State}

theorem signal_lower (h : Orbit.Reference D J t B c C) (hJ : Tendsto J atTop atTop)
    (hd : 0 < d) (hh : ∀ᶠ i in atTop, d * D i (J i) ≤ (F i).H) :
    ∀ᶠ i in atTop, d*c ≤ B^(J i) * (F i).H := by
  filter_upwards [h.bounds,hJ.eventually (eventually_ge_atTop t),hh] with i hi ht hs
  refine (mul_le_mul_of_nonneg_left (hi _ ht le_rfl).1 hd.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs (pow_nonneg (zero_le_one.trans h.one_lt.le) _)

theorem norm_move (ht : IsTranslationInvariant μ) (z : Site) (Y : Reading) :
    ‖read μ (moveBy z Y)‖ = ‖read μ Y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_read,inner_read]
  exact mean_move ht z (Y*Y)

private theorem peak_cov {X Y : Reading} {z : Site} {r a : ℝ}
    (ht : IsTranslationInvariant μ) (hx : E μ X = 0) (ha : 0 < a)
    (hy : DependsOn (moveBy (-z) Y) (ball r : Set Site)ᶜ) :
    |cov μ (moveBy z (a⁻¹ • X)) Y| ≤ a⁻¹ * Projection.D μ X r * ‖read μ Y‖ := by
  have he : cov μ (moveBy z (a⁻¹ • X)) Y = cov μ (a⁻¹ • X) (moveBy (-z) Y) :=
    translation_linked ht z _ _
  rw [he, show cov μ (a⁻¹ • X) (moveBy (-z) Y) = a⁻¹ * cov μ X (moveBy (-z) Y)
      from DFunLike.congr_fun (map_smul (pairing μ) a⁻¹ X) _,
    abs_mul,abs_of_pos (inv_pos.mpr ha),mul_assoc]
  have h := Projection.cov_le μ X _ hy
  rw [center,hx,zero_smul,sub_zero,Projection.vec_eq,norm_move ht] at h
  exact mul_le_mul_of_nonneg_left h (inv_pos.mpr ha).le

theorem peak_zero (hβ : 0 ≤ β) (hB : 0 < B) (hR : B < R) (hc : 0 < c)
    (hC : 0 < C) (hJ : Tendsto J atTop atTop)
    (hh : ∀ᶠ i in atTop, c ≤ B^(J i) * (F i).H)
    (hp : Orbit.Peak D R n) {y : Point}
    {X : ℕ → Reading} {z : ℕ → Site} {r : ℕ → ℕ → ℝ}
    (hx : ∀ᶠ i in atTop, E (XY.freeState β) (X i) = 0 ∧
      (F i).X y = moveBy (z i) ((D i (n i))⁻¹ • X i) ∧
      ∀ k, D i k = Projection.D (XY.freeState β) (X i) (r i k))
    (hy : ∀ᶠ i in atTop, ‖read (XY.freeState β) (F i).Y‖ ≤ C ∧
      DependsOn (moveBy (-(z i)) (F i).Y) (ball (r i (n i + (J i-1))) : Set Site)ᶜ) :
    Tendsto (fun i => (F i).ell β ((F i).X y)) atTop (𝓝 0) := by
  have hr := hB.trans hR
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hB hr).le
    ((div_lt_one hr).mpr hR)).comp hJ).const_mul (R*C/c)
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [hx,hy,hh,hp.pos,hJ.eventually (eventually_ge_atTop 1)] with i hi hj hH hd h₁
  obtain ⟨ha,he,hm⟩ := hi
  have hpos := pos_of_mul_pos_right (hc.trans_le hH) (pow_pos hB _).le
  have hcov := peak_cov (XY.freeState_stationary hβ) ha hd hj.2
  rw [← hm] at hcov
  have hb : (D i (n i))⁻¹ * D i (n i + (J i-1)) ≤ R / R^(J i) := by
    have h := mul_le_mul_of_nonneg_left (hp.outer i (J i-1)) hr.le
    rw [← mul_assoc, ← pow_succ',Nat.sub_add_cancel h₁] at h
    rw [inv_mul_le_iff₀ hd, ← mul_div_assoc, le_div_iff₀ (pow_pos hr _)]
    rwa [mul_comm _ (R^J i),mul_comm (D i (n i))]
  change |(F i).ell β ((F i).X y)| ≤ _
  rw [Frame.ell,he,abs_div,abs_of_pos hpos,Function.comp_apply,div_pow]
  refine (div_le_div_of_nonneg_right (hcov.trans
    (mul_le_mul hb hj.1 (norm_nonneg _) (by positivity))) hpos.le).trans ?_
  rw [div_le_iff₀ hpos]
  calc
    _ = R / R^(J i) * C / c * c := (div_mul_cancel₀ _ hc.ne').symm
    _ ≤ R / R^(J i) * C / c * (B^(J i) * (F i).H) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
