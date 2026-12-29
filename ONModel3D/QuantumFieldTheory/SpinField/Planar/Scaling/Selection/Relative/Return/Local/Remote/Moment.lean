module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment

/-! Bounded tables give uniform bounds for their actual exterior
predictions. Interpolation turns the spectral second-moment estimate into
finite moment bounds and pays for an initial interval of spatial layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit Stress
open Letter.Packet.Field
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (Band)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {T : Finset Site}

theorem expand_ae_bound (q : Letters A) (f : (↥T → A) → ℝ) :
    ∀ᵐ σ ∂q.toMeasure, |(Hilbert.tests q).expand T f σ| ≤ ‖f‖ := by
  filter_upwards [Meet.Terminal.evaluate_word q T f] with σ hσ
  rw [hσ,Function.comp_apply,← Real.norm_eq_abs]
  exact norm_le_pi_norm f _

theorem exterior_ae_bound (D : ℕ) (q : Letters A) (f : (↥T → A) → ℝ) :
    let F := (Hilbert.tests q).expand T f
    ∀ᵐ σ ∂q.toMeasure,
      |(condExpL2 ℝ ℝ (exterior_le (A := A) D) F : Hilbert q) σ| ≤ ‖f‖ := by
  intro F
  have h := (Lp.memLp F).condExpL2_ae_eq_condExp (𝕜 := ℝ) (exterior_le D)
  rw [Lp.toLp_coeFn] at h
  filter_upwards [h,ae_bdd_abs_condExp_of_ae_bdd_abs (m := Reference.exterior A (box D))
    (expand_ae_bound q f)] with σ h₁ h₂
  rw [h₁]
  exact h₂

omit [Fintype A] [MeasurableSingletonClass A] in
private theorem enorm_bounded (x : Hilbert q) {C : ℝ}
    (h : ∀ᵐ σ ∂q.toMeasure, |x σ| ≤ C) (p : ℝ≥0∞) :
    eLpNorm x p q.toMeasure ≤ ENNReal.ofReal C := by
  simpa only [measure_univ,ENNReal.one_rpow,one_mul,Real.norm_eq_abs] using
    eLpNorm_le_of_ae_bound (p := p) (Lp.memLp x).aestronglyMeasurable
      (h.mono fun σ hσ => (Real.norm_eq_abs _).trans_le hσ)

theorem exterior_memLp (D : ℕ) (q : Letters A) (f : (↥T → A) → ℝ) (p : ℝ≥0∞) :
    MemLp (condExpL2 ℝ ℝ (exterior_le (A := A) D) ((Hilbert.tests q).expand T f) :
      Hilbert q) p q.toMeasure :=
  lt_of_le_of_lt (enorm_bounded _ (exterior_ae_bound D q f) p) ENNReal.ofReal_lt_top

variable [Nonempty A] {Q : FieldLaw 2} {Δ a : ℝ} {m n D p : ℕ} (v : Model Q Δ m A)

theorem remote_moment (ha : 0 ≤ a) (hD : 16*(n+1) ≤ D) (hp : 2 ≤ p)
    (f : (↥(box n) → A) → ℝ)
    (hf : (v.cylinder f).read v.system ∈
      (Band (magneticExtension (normalizedKernel Q)) Δ (a*(p:ℝ)))ᗮ) :
    let Y : Hilbert v.q := condExpL2 ℝ ℝ (exterior_le (A := A) D)
      ((Hilbert.tests v.q).expand (box n) f)
    lpNorm Y p v.q.toMeasure ≤ (16*((n:ℝ)+1))^a * (D:ℝ)^(-a) * ‖f‖ := by
  intro Y
  let F := (Hilbert.tests v.q).expand (box n) f
  let L := 16*((n:ℝ)+1)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hD' : 0 ≤ (D:ℝ) := Nat.cast_nonneg _
  have hF : ‖F‖ ≤ ‖f‖ := by
    rw [Lp.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (enorm_bounded F (expand_ae_bound v.q f) 2)).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  have hY : lpNorm Y (↑(2*p:ℕ)) v.q.toMeasure ≤ ‖f‖ := by
    rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (enorm_bounded Y (exterior_ae_bound D v.q f) _)).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  have h2 : ‖Y‖ ≤ L^(a*(p:ℝ)) * (D:ℝ)^(-(a*(p:ℝ))) * ‖F‖ :=
    remote_condExp v (mul_nonneg ha (Nat.cast_nonneg p)) hD f hf
  have h2' := h2.trans (mul_le_mul_of_nonneg_left hF
    (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hD' _)))
  apply (pow_le_pow_iff_left₀ lpNorm_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hD' _)) (norm_nonneg _))
    (show p ≠ 0 by omega)).mp
  refine (Moment.bound (by positivity) hp (exterior_memLp D v.q f _) h2' hY).trans_eq ?_
  rw [← neg_mul,Real.rpow_mul_natCast hL,Real.rpow_mul_natCast hD',mul_pow,mul_pow,
    mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p)]

theorem remote_front (ha : 0 ≤ a) (hD : 16*(n+1) ≤ D) (hp : 2 ≤ p)
    (f : (↥(box n) → A) → ℝ)
    (hf : (v.cylinder f).read v.system ∈
      (Band (magneticExtension (normalizedKernel Q)) Δ (a*(p:ℝ)))ᗮ)
    (k N : ℕ) :
    let Y : Hilbert v.q := condExpL2 ℝ ℝ (exterior_le (A := A) D)
      ((Hilbert.tests v.q).expand (box n) f)
    ∑ j ∈ Finset.range N, Moment.price v.fixed k p Y j ≤
      2*(N:ℝ)^(k+1) * ((16*((n:ℝ)+1))^a * (D:ℝ)^(-a) * ‖f‖) := by
  intro Y
  let M := (16*((n:ℝ)+1))^a * (D:ℝ)^(-a) * ‖f‖
  have hY : lpNorm Y p v.q.toMeasure ≤ M := remote_moment v ha hD hp f hf
  have hj (j : ℕ) (hj : j ∈ Finset.range N) :
      Moment.price v.fixed k p Y j ≤ (N:ℝ)^k * (2*M) := by
    have hweight : Orbit.weight k j ≤ (N:ℝ)^k := by
      change ((j:ℝ)+1)^k ≤ (N:ℝ)^k
      refine pow_le_pow_left₀ (by positivity) ?_ _
      exact_mod_cast show j+1 ≤ N from Finset.mem_range.mp hj
    have hm := (Moment.slice_moment v.fixed j (exterior_memLp D v.q f (p:ℝ≥0∞))
      (by omega : 1 ≤ p)).2
    exact mul_le_mul hweight (hm.trans (mul_le_mul_of_nonneg_left hY (by norm_num)))
      lpNorm_nonneg (by positivity)
  refine (Finset.sum_le_sum hj).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
