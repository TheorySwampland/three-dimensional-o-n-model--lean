module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Evaluation.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The posterior of one finite word after any number of steps has an
exponential tail in every moment. The input is charged in twice that
moment and no factor depends on the number of steps. -/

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
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

private theorem bounded {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r t N M s : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {ε T : ℝ}
      (hc : Meet.Mixing.Interior K) (hq : ∀ i S x, 0 < entries (q i) S x)
      (hs : ∀ i < t+1, K.push (q i) = q (i+1)) (u : Word A N → ℝ), ε ≤ η →
      Tree.Visits ν (q 0).toMeasure id (Tree.power (Meet.Terminal.rule hc) t) s ε →
      N ≤ Tree.combine M (Tree.extent r t) → M ≤ s → 0 ≤ T → (∀ x, |u x| ≤ T) →
      ‖Spatial.tower hq ((Hilbert.tests (q 0)).expand (box N) u) (t+1) hs-
        (Hilbert.sample (q (t+1)) (hq (t+1))).localize (box s)
          (Spatial.tower hq ((Hilbert.tests (q 0)).expand (box N) u) (t+1) hs)‖ ≤
        C*(1+(s:ℝ))*exp (-(c*((s:ℝ)-M)))*T := by
  obtain ⟨η,C,c,hη,hC,hc',hpred⟩ := Spatial.prediction hν Current.bounded_twist
  refine ⟨η,hη,C,hC,c,hc',?_⟩
  intro A _ _ _ _ r t N M s K q ε T hc hq hs u hε hv hN hM hT hu
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  obtain ⟨ho,hg⟩ := Spatial.predicts hc hq u hs
  exact hpred (hq (t+1)) _ hN hM ho hg hT ⟨measurable_of_finite _,hu⟩
    (fun _ => Meet.Separation.relax hv hε)

private theorem cut [Nonempty A] {r N : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A}
    (hq : ∀ i S x, 0 < entries (q i) S x) (f : Word A N → ℝ) (t : ℕ)
    (hs : ∀ i < t, K.push (q i) = q (i+1)) {k s : ℕ} (hk : 1 ≤ k) {B δ T : ℝ}
    (hT : T = lpNorm ((Hilbert.tests (q 0)).expand (box N) f) (2*(2*k):ℕ)
      (q 0).toMeasure*exp (δ*s))
    (hu : lpNorm (Spatial.tower hq ((Hilbert.tests (q 0)).expand (box N) (clip T f)) t hs-
      (Hilbert.sample (q t) (hq t)).localize (box s) (Spatial.tower hq
        ((Hilbert.tests (q 0)).expand (box N) (clip T f)) t hs) : Hilbert (q t))
        (2*k:ℕ) (q t).toMeasure ≤ B*exp (-(δ*s))*
          lpNorm ((Hilbert.tests (q 0)).expand (box N) f) (2*(2*k):ℕ) (q 0).toMeasure) :
    let X := Spatial.tower hq ((Hilbert.tests (q 0)).expand (box N) f) t hs
    lpNorm (X-(Hilbert.sample (q t) (hq t)).localize (box s) X : Hilbert (q t))
      (2*k:ℕ) (q t).toMeasure ≤ (B+2)*exp (-(δ*s))*
        lpNorm ((Hilbert.tests (q 0)).expand (box N) f) (2*(2*k):ℕ) (q 0).toMeasure := by
  let R := lpNorm ((Hilbert.tests (q 0)).expand (box N) f) (2*(2*k):ℕ) (q 0).toMeasure
  subst hT
  let u := clip (R*exp (δ*s)) f
  let Xu := Spatial.tower hq ((Hilbert.tests (q 0)).expand (box N) u) t hs
  let Xv := Spatial.tower hq ((Hilbert.tests (q 0)).expand (box N) (f-u)) t hs
  have hsplit : Spatial.tower hq ((Hilbert.tests (q 0)).expand (box N) f) t hs = Xu+Xv := by
    have h₁ : Xv = Spatial.tower hq ((Hilbert.tests (q 0)).expand (box N) f) t hs-Xu := by
      unfold Xv Xu
      rw [← tower_sub,← Meet.Reading.Tests.expand_sub]
    rw [h₁,add_sub_cancel]
  have hm := (tower_memLp hq (box N) u t hs (show 1 ≤ 2*k by omega)).1
  obtain ⟨hm',hle'⟩ := tower_memLp hq (box N) (f-u) t hs (show 1 ≤ 2*k by omega)
  have hv : lpNorm (Xv-(Hilbert.sample (q t) (hq t)).localize (box s) Xv : Hilbert (q t))
      (2*k:ℕ) (q t).toMeasure ≤ 2*exp (-(δ*s))*R := by
    refine (residual_moment (hq t) Xv (by omega) hm' (box s)).2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hle'.trans ?_) zero_le_two
    rw [mul_comm (exp _),Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
    exact high (hq 0) (box N) f hk (Real.exp_pos _)
  intro X
  have hX : X = Xu+Xv := hsplit
  rw [hX]
  exact ((add_residual (hq t) Xu Xv (by omega) (box s) hm).trans
    (add_le_add hu hv)).trans_eq (by ring)

theorem tail {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ k : ℕ, 1 ≤ k → ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r t N M s : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {ε : ℝ}
      (hc : Meet.Mixing.Interior K) (hq : ∀ i S x, 0 < entries (q i) S x)
      (hs : ∀ i < t+1, K.push (q i) = q (i+1)) (f : Word A N → ℝ), ε ≤ η →
      Tree.Visits ν (q 0).toMeasure id (Tree.power (Meet.Terminal.rule hc) t) s ε →
      N ≤ Tree.combine M (Tree.extent r t) → 2*M ≤ s →
      let F := (Hilbert.tests (q 0)).expand (box N) f
      let X := Spatial.tower hq F (t+1) hs
      lpNorm (X-(Hilbert.sample (q (t+1)) (hq (t+1))).localize (box s) X :
        Hilbert (q (t+1))) (2*k:ℕ) (q (t+1)).toMeasure ≤
        C*exp (-(c*s))*lpNorm F (2*(2*k):ℕ) (q 0).toMeasure := by
  obtain ⟨η,hη,C₁,hC₁,c₁,hc₁,hpred⟩ := bounded hν
  refine ⟨η,hη,fun k hk => ?_⟩
  obtain ⟨B,hB,hprice⟩ := price hC₁ hc₁ hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨c₁/(16*k),by positivity,B+2,by positivity,?_⟩
  intro A _ _ _ _ r t N M s K q ε hc hq hs f hε hv hN hM
  let T := lpNorm ((Hilbert.tests (q 0)).expand (box N) f) (2*(2*k):ℕ) (q 0).toMeasure*
    exp (c₁/(16*k)*s)
  refine cut hq f (t+1) hs hk (T := T) rfl ?_
  have hR : 0 ≤ lpNorm ((Hilbert.tests (q 0)).expand (box N) f) (2*(2*k):ℕ) (q 0).toMeasure :=
    lpNorm_nonneg
  have hT : 0 ≤ T := mul_nonneg hR (Real.exp_pos _).le
  obtain ⟨hm,hle⟩ := tower_memLp hq (box N) (clip T f) (t+1) hs (show 1 ≤ 2*(2*k) by omega)
  exact hprice hM hT lpNorm_nonneg (interpolated (hq (t+1)) _ hk (box s) hm
    (hle.trans (low (hq 0) (box N) f hT (by omega)))
    (hpred hc hq hs (clip T f) hε hv hN (by omega) hT (abs_clip_le_cut hT f))) hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport
