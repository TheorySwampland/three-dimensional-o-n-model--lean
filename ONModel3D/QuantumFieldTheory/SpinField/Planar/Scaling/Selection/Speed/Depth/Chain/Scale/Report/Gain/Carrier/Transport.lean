module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The iterated block-summed posterior keeps exponentially decaying
layers. The new decay rate and all constants are uniform in the number
of steps, except for the volume of one large block. The moment is halved. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Filter Finset MeasureTheory NonGaussian Reference
open Carrier.Feedback (summed layer_norm)
open Meet.Reading (Hilbert)
open Meet.Restart
open Real (exp)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical Topology ENNReal

namespace Transport

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem summed_hasSum {q : Letters A} {f : ∀ r, Word A r → ℝ} {k : ℕ} {d D : ℝ} (hd : 0 < d)
    (hk : 1 ≤ k) (hf : Decays q (2*k) d D f) :
    HasSum (fun l => (Hilbert.tests q).expand (box l) (f l)) (summed q f) := by
  refine (Summable.of_norm_bounded hf.summable fun l => ?_).hasSum
  exact (layer_norm hk l).trans (le_mul_of_one_le_left lpNorm_nonneg
    (Real.one_le_exp (by positivity)))

theorem block_word {q : Letters A} (hh : Homogeneous q) (hq : ∀ S x, 0 < entries q S x)
    (e l : ℕ) (f : ∀ r, Word A r → ℝ) :
    ∃ w : Word A (l+e) → ℝ, (Hilbert.tests q).expand (box (l+e)) w =
      blockSum hh e ((Hilbert.tests q).expand (box l) (f l)) := by
  let P := Hilbert.sample q hq
  have h : P.localize (box (l+e)) (blockSum hh e ((Hilbert.tests q).expand (box l) (f l))) =
      blockSum hh e ((Hilbert.tests q).expand (box l) (f l)) := by
    rw [blockSum_apply,map_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Layer.translate_expand]
    refine P.localize_expand (fun i hi => ?_) _
    rw [Nat.add_comm]
    exact translated_box_mem u.property hi
  exact ⟨_,(P.localize_apply _ _).symm.trans h⟩

theorem block_size {q : Letters A} (hh : Homogeneous q) (e l : ℕ) (f : ∀ r, Word A r → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    lpNorm (blockSum hh e ((Hilbert.tests q).expand (box l) (f l))) k q.toMeasure ≤
      (width e:ℝ)^3*layer_size q k f l := by
  have he : blockSum hh e ((Hilbert.tests q).expand (box l) (f l)) = packet hh f l (box e) := by
    rw [blockSum_apply]
    exact sum_coe_sort (box e) fun u => atom hh f l u
  rw [he]
  refine (packet_bound hh f hk l (box e)).2.trans_eq ?_
  rw [box_card,Nat.cast_pow]
  rfl

theorem advanceTower_hasSum [Nonempty A] {r : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A}
    (hh : ∀ i, Homogeneous (q i)) (hq : ∀ i S x, 0 < entries (q i) S x)
    {F : ℕ → Hilbert (q 0)} {f : Hilbert (q 0)} (hF : HasSum F f) (t : ℕ)
    (hs : ∀ i < t, K.push (q i) = q (i+1)) :
    HasSum (fun l => advanceTower hh hq (F l) t hs) (advanceTower hh hq f t hs) := by
  induction t with
  | zero => exact hF
  | succ t ih =>
    refine ContinuousLinearMap.hasSum (advance (hh t) (hq t) (hs t (Nat.lt_succ_self _))) ?_
    exact ih fun i hi => hs i (Nat.lt_succ_of_lt hi)

end Transport

open Transport

theorem transport {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ k : ℕ, 1 ≤ k → ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r t : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {ε d D : ℝ}
      {f : ∀ l, Word A l → ℝ} (hc : Meet.Mixing.Interior K) (hh : ∀ i, Homogeneous (q i))
      (hq : ∀ i S x, 0 < entries (q i) S x) (hs : ∀ i < t+1, K.push (q i) = q (i+1)),
      ε ≤ η →
      (∀ n ≥ 4, Tree.Visits ν (q 0).toMeasure id
        (Tree.power (Meet.Terminal.rule hc) t) n ε) →
      0 < d → Decays (q 0) (2*(2*k)) d D f →
      ∃ g : ∀ l, Word A l → ℝ,
        Decays (q (t+1)) (2*k) (min c (d*(width r:ℝ)^(t+1)/2)) (C*(width r:ℝ)^(3*(t+1))*D) g ∧
        summed (q (t+1)) g = advanceTower hh hq (summed (q 0) f) (t+1) hs := by
  obtain ⟨η,hη,htail⟩ := tail hν
  refine ⟨η,hη,fun k hk => ?_⟩
  obtain ⟨c,hc₀,C,hC,htail⟩ := htail k hk
  have hr : 0 < 1-exp (-(c/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hc₀]))
  refine ⟨c/2,by positivity,exp (2*c)+2*C*exp c/(1-exp (-(c/2))),by positivity,?_⟩
  intro A _ _ _ _ r t K q ε d D f hc hh hq hs hε hv hd hf
  let e := Tree.extent r t
  let W := width e
  have hW : W = width r^(t+1) := Tree.width_extent r t
  let F (l : ℕ) := (Hilbert.tests (q 0)).expand (box l) (f l)
  let X (l : ℕ) := advanceTower hh hq (F l) (t+1) hs
  let E (l : ℕ) := (W:ℝ)^3*layer_size (q 0) (2*(2*k)) f l
  have hX (l : ℕ) : ∃ w : Word A (l+e) → ℝ,
      X l = Spatial.tower hq ((Hilbert.tests (q 0)).expand (box (l+e)) w) (t+1) hs ∧
      lpNorm ((Hilbert.tests (q 0)).expand (box (l+e)) w) (2*(2*k):ℕ) (q 0).toMeasure ≤ E l := by
    obtain ⟨w,hw⟩ := block_word (hh 0) (hq 0) e l f
    refine ⟨w,?_,?_⟩
    · rw [hw]
      exact advanceTower_eq hh hq (F l) t hs
    · rw [hw]
      exact block_size (hh 0) e l f (by omega)
  have hexp : ((2*k:ℕ):ℝ≥0∞) ≤ (2*(2*k):ℕ) := by exact_mod_cast (show 2*k ≤ 2*(2*k) by omega)
  have hm (l : ℕ) : MemLp (X l) (2*k:ℕ) (q (t+1)).toMeasure ∧
      lpNorm (X l) (2*k:ℕ) (q (t+1)).toMeasure ≤ E l := by
    obtain ⟨w,hw,hE⟩ := hX l
    obtain ⟨h₁,h₂⟩ := tower_memLp hq (box (l+e)) w (t+1) hs (show 1 ≤ 2*(2*k) by omega)
    rw [← hw] at h₁ h₂
    refine ⟨h₁.mono_exponent hexp,le_trans ?_ (h₂.trans hE)⟩
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono h₁.ne
      (eLpNorm_le_eLpNorm_of_exponent_le hexp)
  have hsum : Summable fun l : ℕ => exp (d*l)*E l :=
    (hf.summable.mul_left ((W:ℝ)^3)).congr fun l => by unfold E; ring
  have hD : ∑' l : ℕ, exp (d*l)*E l ≤ (W:ℝ)^3*D := by
    have he : (fun l : ℕ => exp (d*l)*E l) =
        fun l : ℕ => (W:ℝ)^3*(exp (d*l)*layer_size (q 0) (2*(2*k)) f l) := by
      funext l
      unfold E
      ring
    rw [he,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hf.bound (by positivity)
  have ht (l s : ℕ) (h : 2*(l/W)+4 ≤ s) :
      lpNorm (X l-(Hilbert.sample (q (t+1)) (hq (t+1))).localize (box s) (X l) :
        Hilbert (q (t+1))) (2*k:ℕ) (q (t+1)).toMeasure ≤ C*exp (-(c*s))*E l := by
    obtain ⟨w,hw,hE⟩ := hX l
    have hN : l+e ≤ Tree.combine (l/W+1) e := by
      have := Nat.lt_mul_div_succ l (show 0 < W from width_pos e)
      rw [Nat.mul_comm] at this
      exact Nat.add_le_add_right this.le e
    rw [hw]
    exact (htail hc hq hs w hε (hv s (by omega)) hN (by omega)).trans
      (mul_le_mul_of_nonneg_left hE (by positivity))
  obtain ⟨g,hg,hg'⟩ := relayer (hq (t+1)) (show 2 ≤ 2*k by omega) hc₀ hC.le hd
    (show 0 < W from width_pos e) X E (fun l => (hm l).1) (fun l => (hm l).2) ht hsum hD
  refine ⟨g,?_,hg'.trans (advanceTower_hasSum hh hq
    (summed_hasSum hd (show 1 ≤ 2*k by omega) hf) (t+1) hs).tsum_eq⟩
  have h₁ : (W:ℝ) = (width r:ℝ)^(t+1) := by rw [hW,Nat.cast_pow]
  have h₂ : (W:ℝ)^3 = (width r:ℝ)^(3*(t+1)) := by rw [h₁,← pow_mul,Nat.mul_comm]
  rw [h₂,h₁,← mul_assoc] at hg
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
