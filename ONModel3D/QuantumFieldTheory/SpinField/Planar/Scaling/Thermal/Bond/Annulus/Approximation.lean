module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Template

/-! The same outer test works on every sufficiently fine lattice.
Its error is controlled first in distance to the direction of the
true heat prediction. No sign is assumed for the mixed Gram entry. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {A : Annulus} {J : ℝ → ℝ} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}
    {a ε : ℝ}

/-- Normalization and saturation at one fixed physical radius. -/
structure Aligned (A : Annulus) (Q : FieldLaw 2) (a : ℝ) : Prop where
  norm_sq : Tendsto (fun m => ‖probe Q (A.outer a m)‖ ^ 2) atTop (𝓝 1)
  mixed : Tendsto (fun m => ⟪probe Q (A.inner a m),probe Q (A.outer a m)⟫_ℝ) atTop (𝓝 1)

theorem Profile.aligned (hp : Profile A Q J) (ha : 0 < a) : Aligned A Q a :=
  ⟨hp.norm_sq ha,hp.mixed _ ha⟩

theorem Aligned.norm (hp : Aligned A Q a) :
    Tendsto (fun m => ‖probe Q (A.outer a m)‖) atTop (𝓝 1) := by
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] using hp.norm_sq.sqrt

theorem Transfer.prepare_at (h : Transfer A ν hS f hup) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) (hp : Aligned A Q a) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∃ b B : ℝ, 0 < b ∧ 4*b < a ∧ b < ε*a ∧
      Annular b (A.inner a m) ∧ Annular a (A.outer a m) ∧
      B^2 - 2 * ⟪probe Q (A.inner a m),probe Q (A.outer a m)⟫_ℝ +
        ‖probe Q (A.outer a m)‖ ^ 2 < ε ^ 2 ∧
      ∀ᶠ i in atTop, Control ν a (u i)
        (sample ν hS f (reciprocal (u i) (hup i)) (A.inner a m)) B (ε / 2) := by
  let δ := min (ε / 2) (ε^2 / 2)
  have hd : 0 < δ := lt_min (half_pos he) (half_pos (sq_pos_of_pos he))
  let B := Real.sqrt (1+δ)
  have hb : B^2 - 2*1 + 1 < ε^2 := by
    rw [show B^2 = 1+δ from Real.sq_sqrt (by positivity)]
    linarith only [show δ ≤ ε^2 / 2 from min_le_right _ _,sq_pos_of_pos he]
  have ht := (tendsto_const_nhds (x := B^2) |>.sub (hp.mixed.const_mul 2)).add
    hp.norm_sq
  filter_upwards [h a ha δ hd,A.support a ha ε he,ht.eventually_lt_const hb] with m hm hs ht'
  obtain ⟨hF,b,hb,hba,hbε,hW⟩ := hs
  refine ⟨b,B,hb,hba,hbε,hW,hF,ht',?_⟩
  have hv := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hu
  filter_upwards [hm,(hv.const_mul_atTop ha).eventually_gt_atTop 4] with i hi hj
  have hr : 1 < width a (u i) := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    (by simpa only [Function.comp_apply, one_mul] using hj)
  have hg := (gram_iff hν (hup i) hb hba hW hr).mp hi
  intro G hG
  have hs : δ ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ hd.le (min_le_left _ _) _
  exact ⟨(hg G hG).1,fun hz => ((hg G hG).2 hz).trans
    (mul_le_mul_of_nonneg_right hs (integral_nonneg fun _ => sq_nonneg _))⟩

theorem Transfer.approximate_at (h : Transfer A ν hS f hup) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (hp : Aligned A Q a) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ i in atTop, ∃ c : ℝ, |c| = 1 ∧
      ‖c • near ν a (u i) - read ν hS f (reciprocal (u i) (hup i)) (A.outer a m)‖ < ε := by
  have hd : 0 < ε / 6 := by positivity
  filter_upwards [h.prepare_at hν hu hp ha hd,
    Metric.tendsto_nhds.mp hp.norm _ hd] with m hm hm'
  obtain ⟨b,B,hb,hba,_,hW,hF,he,hg⟩ := hm
  have ht := (strong_read hS f hup ν Q (A.outer a m)).norm hc
  have hv := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hu
  have hw := window_error (hS := hS) hν hc hF hd he
    (hg.mono fun _ hh => hh.norm hν hb hba hW)
  filter_upwards [hw,hg,Metric.tendsto_nhds.mp ht _ hd,
    (hv.const_mul_atTop ha).eventually_gt_atTop 4] with i hi hj hk hl
  have hr : 1 < width a (u i) := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    (by simpa only [Function.comp_apply, one_mul] using hl)
  obtain ⟨c,hc'⟩ := hj.residual hν hb hba hW hr
  have hh := (le_of_sq_le_sq hc' (half_pos hd).le).trans_lt (half_lt_self hd)
  rw [norm_sub_rev,← dist_eq_norm] at hh
  rw [← dist_eq_norm] at hi
  rw [show ε = 6 * (ε / 6) by ring]
  refine orient_near hν (c := c) ?_ ?_
  · rw [← dist_eq_norm,two_mul]
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hh hi)
  · rw [two_mul]
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hk hm')

theorem Transfer.prepare (h : Transfer A ν hS f hup) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) (hp : Profile A Q J) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∃ b B : ℝ, 0 < b ∧ 4*b < a ∧ b < ε*a ∧
      Annular b (A.inner a m) ∧ Annular a (A.outer a m) ∧
      B^2 - 2 * ⟪probe Q (A.inner a m),probe Q (A.outer a m)⟫_ℝ +
        ‖probe Q (A.outer a m)‖ ^ 2 < ε ^ 2 ∧
      ∀ᶠ i in atTop, Control ν a (u i)
        (sample ν hS f (reciprocal (u i) (hup i)) (A.inner a m)) B (ε / 2) :=
  h.prepare_at hν hu (hp.aligned ha) ha he

theorem Transfer.approximate (h : Transfer A ν hS f hup) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (hp : Profile A Q J) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ i in atTop, ∃ c : ℝ, |c| = 1 ∧
      ‖c • near ν a (u i) - read ν hS f (reciprocal (u i) (hup i)) (A.outer a m)‖ < ε :=
  h.approximate_at hν hu hc (hp.aligned ha) ha he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus
