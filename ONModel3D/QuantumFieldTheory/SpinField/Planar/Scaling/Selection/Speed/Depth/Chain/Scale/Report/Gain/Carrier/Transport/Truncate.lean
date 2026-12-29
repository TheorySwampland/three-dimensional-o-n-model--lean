module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Evaluation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Size
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Interpolation
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.DualCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Truncation of one finite word at a level that grows with the depth.
The bounded part interpolates between its variance and a high moment;
the removed part is already small in the lower moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport

open Finset MeasureTheory NonGaussian Reference
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Real (exp)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant (clip abs_clip_le_cut)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine (clip_diff)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem expand_memLp (q : Letters A) (S : Finset Site) (f : (↥S → A) → ℝ) (p : ℝ≥0∞) :
    MemLp ((Hilbert.tests q).expand S f) p q.toMeasure := by
  refine MemLp.of_bound (Lp.memLp _).aestronglyMeasurable (∑ x, ‖f x‖) ?_
  filter_upwards [Meet.Terminal.evaluate_word q S f] with w hw
  rw [hw]
  exact single_le_sum (f := fun y => ‖f y‖) (fun _ _ => norm_nonneg _) (mem_univ _)

theorem tower_sub [Nonempty A] {r : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A}
    (hq : ∀ i S x, 0 < entries (q i) S x) (f g : Hilbert (q 0)) (t : ℕ)
    (hs : ∀ i < t, K.push (q i) = q (i+1)) :
    Spatial.tower hq (f-g) t hs = Spatial.tower hq f t hs-Spatial.tower hq g t hs := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Spatial.tower,ih,map_sub]

theorem residual_moment {p : Letters A} (hp : ∀ S x, 0 < entries p S x) (X : Hilbert p)
    {n : ℕ} (hn : 1 ≤ n) (hX : MemLp X n p.toMeasure) (S : Finset Site) :
    MemLp (X-(Hilbert.sample p hp).localize S X : Hilbert p) n p.toMeasure ∧
      lpNorm (X-(Hilbert.sample p hp).localize S X : Hilbert p) n p.toMeasure ≤
        2*lpNorm X n p.toMeasure := by
  let Y := (Hilbert.sample p hp).localize S X
  have hY : MemLp Y n p.toMeasure :=
    (localize_moment hp S X n hn).trans_lt hX
  have hle : lpNorm Y n p.toMeasure ≤ lpNorm X n p.toMeasure := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono hX.ne (localize_moment hp S X n hn)
  have he : ⇑(X-Y) =ᵐ[p.toMeasure] ⇑X-⇑Y := Lp.coeFn_sub _ _
  refine ⟨(hX.sub hY).ae_eq he.symm,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_congr_ae he,toReal_eLpNorm]
  exact (lpNorm_sub_le hX (by exact_mod_cast hn)).trans
    ((add_le_add le_rfl hle).trans_eq (two_mul _).symm)

theorem low {q : Letters A} (hq : ∀ S x, 0 < entries q S x) (S : Finset Site)
    (f : (↥S → A) → ℝ) {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n) :
    lpNorm ((Hilbert.tests q).expand S (clip T f)) n q.toMeasure ≤ T := by
  refine (pow_le_pow_iff_left₀ lpNorm_nonneg hT hn.ne').mp ?_
  rw [← word_moment hq S (clip T f) hn]
  refine ((table q hq S).mean_mono fun x => ?_).trans_eq
    (UniqueCFT.Report.Law.mean_const _ (T^n))
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le_cut hT f x) _

theorem high {q : Letters A} (hq : ∀ S x, 0 < entries q S x) (S : Finset Site)
    (f : (↥S → A) → ℝ) {k : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : 0 < E) :
    lpNorm ((Hilbert.tests q).expand S
      (f-clip (lpNorm ((Hilbert.tests q).expand S f) (2*(2*k):ℕ) q.toMeasure*E) f))
        (2*k:ℕ) q.toMeasure*E ≤ lpNorm ((Hilbert.tests q).expand S f) (2*(2*k):ℕ) q.toMeasure := by
  let R := lpNorm ((Hilbert.tests q).expand S f) (2*(2*k):ℕ) q.toMeasure
  let T := R*E
  let v := f-clip T f
  let P := table q hq S
  have hR : 0 ≤ R := lpNorm_nonneg
  have hT : 0 ≤ T := mul_nonneg hR hE.le
  change lpNorm ((Hilbert.tests q).expand S v) (2*k:ℕ) q.toMeasure*E ≤ R
  refine (pow_le_pow_iff_left₀ (mul_nonneg lpNorm_nonneg hE.le) hR
    (show 2*k ≠ 0 by omega)).mp ?_
  rw [mul_pow,← word_moment hq S v (by omega)]
  have hR' : P.mean (fun x => |f x|^(2*(2*k))) = R^(2*(2*k)) := word_moment hq S f (by omega)
  have hpoint (x : ↥S → A) : T^(2*k)*|v x|^(2*k) ≤ |f x|^(2*(2*k)) := by
    have hle : |v x| ≤ |f x| := clip_diff (f x) T hT
    rcases le_or_gt |f x| T with h | h
    · obtain ⟨h₁,h₂⟩ := abs_le.mp h
      have hzero : v x = 0 := by
        change f x-clip T f x = 0
        rw [clip,min_eq_left h₂,max_eq_right h₁,sub_self]
      rw [hzero,abs_zero,zero_pow (by omega),mul_zero]
      positivity
    · rw [show 2*(2*k) = 2*k+2*k by omega,pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hT h.le _) (pow_le_pow_left₀ (abs_nonneg _) hle _)
        (by positivity) (by positivity)
  rcases hR.eq_or_lt with hz | hz
  · have hmean : P.mean (fun x => |f x|^(2*(2*k))) = 0 := by
      rw [hR',← hz,zero_pow (by omega)]
    have hzero (x : ↥S → A) : |v x|^(2*k) = 0 := by
      have h₁ : P.mass x*|f x|^(2*(2*k)) ≤ 0 :=
        (single_le_sum (f := fun y => P.mass y*|f y|^(2*(2*k)))
          (fun y _ => mul_nonneg (P.positive y).le (by positivity)) (mem_univ x)).trans_eq hmean
      have h₂ : |f x| = 0 := (pow_eq_zero_iff (by omega)).mp
        ((nonpos_of_mul_nonpos_right h₁ (P.positive x)).antisymm (by positivity))
      have h₃ : |v x| = 0 := ((clip_diff (f x) T hT).trans_eq h₂).antisymm (abs_nonneg _)
      rw [h₃,zero_pow (by omega)]
    simp only [hzero,UniqueCFT.Report.Law.mean_const,zero_mul]
    positivity
  have hmean := (P.mean_mono hpoint).trans_eq hR'
  rw [UniqueCFT.Report.Law.mean_const_mul] at hmean
  have hRk : 0 < R^(2*k) := pow_pos hz _
  refine le_of_mul_le_mul_left ?_ hRk
  calc
    _ = T^(2*k)*P.mean (fun x => |v x|^(2*k)) := by unfold T; rw [mul_pow]; ring
    _ ≤ R^(2*(2*k)) := hmean
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem price {C₁ c₁ : ℝ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) {k : ℕ} (hk : 1 ≤ k) :
    ∃ B > (0:ℝ), ∀ {s M : ℕ} {T z R : ℝ}, 2*M ≤ s → 0 ≤ T → 0 ≤ z →
      z^(2*k) ≤ (C₁*(1+(s:ℝ))*exp (-(c₁*((s:ℝ)-M)))*(R*exp (c₁/(16*k)*s)))*
        (2*(R*exp (c₁/(16*k)*s)))^(2*k-1) → 0 ≤ R → z ≤ B*exp (-(c₁/(16*k)*s))*R := by
  let D := ((1:ℕ).factorial:ℝ)/(c₁/4)^1*exp (c₁/4)
  have hD : 0 < D := by unfold D; positivity
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨2*(1+C₁*D),by positivity,?_⟩
  intro s M T z R hM _ hz h hR
  let δ := c₁/(16*k)
  let e := exp (δ*s)
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hM' : (M:ℝ)*2 ≤ s := by exact_mod_cast (Nat.mul_comm M 2).trans_le hM
  have h₁ : (1+(s:ℝ))*exp (-(c₁*((s:ℝ)-M))) ≤ D*exp (-(c₁/4*s)) := by
    refine le_trans ?_ (polynomial_exp 1 (show 0 < c₁/4 by positivity) hs)
    rw [pow_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hM' hc₁.le]
  have he : e^(2*k) = exp (c₁/8*s) := by
    unfold e δ
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
    ring
  have he' : exp (-(δ*s))^(2*k) = exp (-(c₁/8*s)) := by
    rw [Real.exp_neg,inv_pow,he,← Real.exp_neg]
  refine (pow_le_pow_iff_left₀ hz (by positivity) (show 2*k ≠ 0 by omega)).mp (h.trans ?_)
  have hpow : (R*e)*(2*(R*e))^(2*k-1) ≤ (2*(R*e))^(2*k) := by
    rw [← mul_pow_sub_one (show 2*k ≠ 0 by omega) (2*(R*e))]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) one_le_two)
      (by positivity)
  have hone : C₁*D ≤ (1+C₁*D)^(2*k) :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_right
      (by positivity)) (by omega))
  calc
    _ = C₁*((1+(s:ℝ))*exp (-(c₁*((s:ℝ)-M))))*((R*e)*(2*(R*e))^(2*k-1)) := by ring
    _ ≤ C₁*(D*exp (-(c₁/4*s)))*(2*(R*e))^(2*k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC₁.le) hpow (by positivity) (by positivity)
    _ = (C₁*D)*2^(2*k)*R^(2*k)*(exp (-(c₁/4*s))*exp (c₁/8*s)) := by
      rw [mul_pow,mul_pow R,he]
      ring
    _ = (C₁*D)*2^(2*k)*R^(2*k)*exp (-(c₁/8*s)) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ (1+C₁*D)^(2*k)*2^(2*k)*R^(2*k)*exp (-(c₁/8*s)) := by gcongr
    _ = _ := by
      rw [mul_pow,mul_pow,mul_pow,show c₁/(16*(k:ℝ)) = δ from rfl,he']
      ring

theorem tower_memLp [Nonempty A] {r : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A}
    (hq : ∀ i S x, 0 < entries (q i) S x) (S : Finset Site) (g : (↥S → A) → ℝ) (t : ℕ)
    (hs : ∀ i < t, K.push (q i) = q (i+1)) {n : ℕ} (hn : 1 ≤ n) :
    MemLp (Spatial.tower hq ((Hilbert.tests (q 0)).expand S g) t hs) n (q t).toMeasure ∧
      lpNorm (Spatial.tower hq ((Hilbert.tests (q 0)).expand S g) t hs) n (q t).toMeasure ≤
        lpNorm ((Hilbert.tests (q 0)).expand S g) n (q 0).toMeasure := by
  have hle := tower_moment hq ((Hilbert.tests (q 0)).expand S g) t hs n hn
  have hg := expand_memLp (q 0) S g n
  refine ⟨hle.trans_lt hg,?_⟩
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.ne hle

theorem interpolated {p : Letters A} (hp : ∀ S x, 0 < entries p S x) (X : Hilbert p)
    {k : ℕ} (hk : 1 ≤ k) (S : Finset Site) {T W : ℝ}
    (hX : MemLp X (2*(2*k):ℕ) p.toMeasure) (hle : lpNorm X (2*(2*k):ℕ) p.toMeasure ≤ T)
    (hW : ‖X-(Hilbert.sample p hp).localize S X‖ ≤ W) :
    lpNorm (X-(Hilbert.sample p hp).localize S X : Hilbert p) (2*k:ℕ) p.toMeasure^(2*k) ≤
      W*(2*T)^(2*k-1) := by
  obtain ⟨hz,hz'⟩ := residual_moment hp X (by omega) hX S
  refine (Meet.Reading.Orbit.Moment.interpolate (by omega) hz).trans ?_
  refine mul_le_mul ?_ (pow_le_pow_left₀ lpNorm_nonneg (hz'.trans
    (mul_le_mul_of_nonneg_left hle zero_le_two)) _) (pow_nonneg lpNorm_nonneg _)
    ((norm_nonneg _).trans hW)
  rw [← toReal_eLpNorm]
  exact (Lp.norm_def _).symm.trans_le hW

theorem add_residual {p : Letters A} (hp : ∀ S x, 0 < entries p S x) (X Y : Hilbert p)
    {n : ℕ} (hn : 1 ≤ n) (S : Finset Site) (hX : MemLp X n p.toMeasure) :
    lpNorm (X+Y-(Hilbert.sample p hp).localize S (X+Y) : Hilbert p) n p.toMeasure ≤
      lpNorm (X-(Hilbert.sample p hp).localize S X : Hilbert p) n p.toMeasure+
      lpNorm (Y-(Hilbert.sample p hp).localize S Y : Hilbert p) n p.toMeasure := by
  rw [map_add,add_sub_add_comm,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_add _ _),
    toReal_eLpNorm]
  exact lpNorm_add_le (residual_moment hp X hn hX S).1 (by exact_mod_cast hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport
