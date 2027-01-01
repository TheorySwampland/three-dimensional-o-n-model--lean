module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Local.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a fixed small aperture the calibration and all small-hole
errors are linear both in the scalar amplitude and in the dose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Stress.Fixed Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_zero expense)
open Equator.Quiet.Profile.Insertion.Frame (transferCost)
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

def localCost {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ} (P : Pricing ν B) (T : Rate ν)
    (C K σ b w : ℝ) :=
  |Cloud.diffCost P T C K 1 σ w * (b/w)^(σ/2)| +
    Expansion.counter T C 1 * b^(-(1:ℝ)) * (P.magnetic * w^(-(3/4:ℝ)))

theorem correction (s : Cloud.Slice F C a q x l) (hH : 1 ≤ H)
    (hc : |F.correction 1 z ω| ≤ H*a) (hb : b ∈ Icc l 1) (T : Rate F.ν) :
    |F.correction b z ω| ≤ Expansion.counter T C 1 * b^(-(1:ℝ)) * H*a := by
  have ha := s.size
  have hv : |F.correction 1 z ω/a| ≤ H := by
    rwa [abs_div,abs_of_pos ha,div_le_iff₀ ha]
  have hu := Expansion.counter_le s hv ⟨hb.1,le_rfl⟩ hb.2 T
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ ha.le)
  rw [mul_right_comm _ _ H]
  have hp := (exp_pos _).trans_le (s.scale.trans hb.1)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have ht := Expansion.counter_nonneg T C 0
  unfold Expansion.counter at ht ⊢
  rw [abs_of_nonneg (zero_le_one.trans hH),abs_one]
  rw [abs_zero,add_zero] at ht
  linarith only [le_mul_of_one_le_right ht hH]

theorem small (s : Cloud.Slice F C a q x l) (hp : F.Ready P l)
    (hb : 34*b ≤ 1) (hw : T.margin*b = w) (hs : 8*w ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hq : q ≤ σ/2) (hk : Edge K) (hK : 0 < K)
    (hu : u ∈ Icc l b) (hB : 1 ≤ B) (hf : PositiveSource f B) (hd : d ∈ Ioc (0:ℝ) 1)
    (hv : ∀ y, dist y (F.position z) ≤ 4 → f y ≤ d)
    (hh : ∀ y, dist y (F.position z) ≤ 1 →
      |f y - f (F.position z)| ≤ d * dist y (F.position z)^σ)
    (hH : 1 ≤ H) (hc : |F.correction 1 z ω| ≤ H*a) :
    Paid (F.region z w) (F.site f) (F.insert u z f ω - F.mask b z f (shift z F.A))
      (localCost P T C K σ b w * H * a * d) := by
  have hl := hu.1.trans hu.2
  have hb' := hp.positive.trans_le hl
  have hw' : b ≤ w := by linarith only [T.margin_mul hb'.le,hw,hb']
  have hw₁ : w ∈ Ioc (0:ℝ) 1 := ⟨hb'.trans_le hw',by linarith only [hs]⟩
  have ha := s.size
  have hb₁ : b ≤ 1 := by linarith only [hb]
  obtain ⟨g,h,hg⟩ := trial hB hf hd hv hh hb
  have hm := h.sum ((s.chain T).slice hu.1 hb₁)
    (hp.extend hu.1 (by linarith only [hu.2,hb])) hu.2 hw.le hs
    (by linarith only [hs]) hσ hq s.sign (s.scale.trans hu.1)
    (s.small.trans (pow_le_pow_left₀ hp.positive.le hu.1 2)) hk hK zero_le_one hg ω
  have ht := Cloud.diffCost_le (K := K) (H := 1) (σ := σ) (C := C) P T hw₁
    ha s.power s.error hb'.le
  rw [abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha] at ht
  have he := correction s hH hc ⟨hl,hb₁⟩ T
  have hy := (hp.extend (hl.trans hw') hs).paid_magnetic hf z
  have hf' := hv (F.position z) (by simp)
  have hc' := mul_le_mul he hf' (hf.range _).1 ((abs_nonneg _).trans he)
  rw [← abs_of_nonneg (hf.range (F.position z)).1,← abs_mul] at hc'
  have hn := ((hy.smul _).neg.mono (mul_le_mul_of_nonneg_right hc' hy.nonneg))
  have hx := hm.add hn
  have heq : F.insert u z f ω - F.insert b z f ω +
      -((F.correction b z ω * f (F.position z)) • F.point (F.position z)) =
      F.insert u z f ω - F.mask b z f (shift z F.A) := by
    rw [Frame.insert_mask F b]; abel
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hH)) ha.le)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hd.1.le
  rw [heq] at hx
  refine hx.mono ((add_le_add h₂ le_rfl).trans_eq ?_)
  unfold localCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
