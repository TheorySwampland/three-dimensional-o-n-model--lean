module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Root.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Root.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.General

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An extended report uses two mixed root moments and one two-root
moment. The first moment retains the mass avoiding the exact record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge
open NonGaussian.Bridge.Prediction (coord coord_cont observedSites misses)
open Equator.Window.Bridge (Channel miss miss_at)
open Equator.Window.Prediction (magnetic_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem avoiding_mass (hν : IsFreeBoundaryState betaChi ν) {Λ J : Finset Site}
    (x y : ↥Λ) :
    (misses (freeGraph betaChi_pos.le Λ) (observedSites Λ J) x y).toReal =
      twoPoint ν (y.val-x.val) * miss ν J x.val y.val Λ := by
  rw [miss_at]
  exact (Channel.fraction_mass _ _ _ _ (response_le_twoPoint hν le_rfl x y)).symm

theorem charge (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (R : ℕ) {Λ : Finset Site} {I L : Type} [Fintype I] [Fintype L]
      {E : ℝ} (Y : Channel ↥Λ I) (B : Channel ↥Λ L) (S : Finset ↥Λ)
      (i j : Fin 2) (x y : ↥Λ) (F G : (↥Λ → Spin 2) → ℝ),
      move x.val (box (R+1)) ⊆ Λ → move y.val (box (R+1)) ⊆ Λ →
      (∀ z ∈ S, z.val ∉ move x.val (box R) ∧ z.val ∉ move y.val (box R)) →
      (R:ℝ)+1+R < dist x.val y.val →
      Continuous F → Continuous G → (∀ σ, |F σ| ≤ 1) → (∀ σ, |G σ| ≤ 1) →
      DependsOn F {z : ↥Λ | z.val ∉ move x.val (box R)} →
      DependsOn G {z : ↥Λ | z.val ∉ move y.val (box R)} →
      (∀ k, 0 ≤ Y.amp k) → (∀ k, 0 ≤ B.amp k) →
      (∀ k, Y.price k ≤ E/boxSum ν R) → (∀ k, (Y.join B).price k ≤ E/boxSum ν R) →
      let g := freeGraph betaChi_pos.le Λ
      let T := Y.join B
      let A p := Flow.connected Y g S (coord i x) F (Flow.before p)
      let C := Flow.connected T g S (coord j y) (coord i x)
      let D := Flow.connected T g S (coord j y) G
      let a := K * Real.sqrt (1+|E|) * Equator.Window.Prediction.magnetic ν R
      let b := K * (1+|E|) * Equator.Window.Prediction.magnetic ν R * Equator.Window.Prediction.magnetic ν R
      (∫ p, |A p*(C p*D p)| ∂(T.joint g S).toMeasure) ≤
        4*a*a*b^(1-β)*(misses g S x y).toReal^β := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2/(1-β)+1)
  let n := 2*(l+1)
  have hn : 0 < n := by unfold n; positivity
  have he : Even n := even_two.mul_right _
  have horder : 2/(1-β)+1 ≤ (n:ℝ) := by
    unfold n
    push_cast
    linarith only [hl,Nat.cast_nonneg (α := ℝ) l]
  obtain ⟨K₁,hK₁,hmixed⟩ := mixed hν ht hn he
  obtain ⟨K₂,hK₂,hpair⟩ := Root.pair hν ht hn he
  let K := max K₁ K₂
  have hK : 1 ≤ K := hK₁.trans (le_max_left ..)
  refine ⟨K,hK,?_⟩
  intro R Λ I L _ _ E Y B S i j x y F G hx hy hS hd hf hg hF hG hFo hGo hY hB hYp hBp
  let g := freeGraph betaChi_pos.le Λ
  let T := Y.join B
  let μ := (T.joint g S).toMeasure
  let a := K * Real.sqrt (1+|E|) * Equator.Window.Prediction.magnetic ν R
  let b := K * (1+|E|) * Equator.Window.Prediction.magnetic ν R * Equator.Window.Prediction.magnetic ν R
  let A₀ := Flow.connected Y g S (coord i x) F
  let A (p : Channel.Data ↥Λ (I ⊕ L)) := A₀ (Flow.before p)
  let C := Flow.connected T g S (coord j y) (coord i x)
  let D := Flow.connected T g S (coord j y) G
  have hT (k : I ⊕ L) : 0 ≤ T.amp k := by cases k with
    | inl k => exact hY k
    | inr k => exact hB k
  have hmag := magnetic_pos hν R
  have hK₀ := zero_lt_one.trans_le hK
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hscale₁ : K₁ * Real.sqrt (1+|E|) * Equator.Window.Prediction.magnetic ν R ≤ a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Real.sqrt_nonneg _)) hmag.le
  have hscale₂ : K₂ * (1+|E|) * Equator.Window.Prediction.magnetic ν R * Equator.Window.Prediction.magnetic ν R ≤ b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hmag.le) hmag.le
  have ha₀ : Bounded A₀ := Flow.connected_bounded Y g S (coord_cont i x) hf
  have haN : (∫ p, |A p|^n ∂μ) ≤ a^n := by
    change (∫ p, |A₀ (Flow.before p)|^n ∂(T.joint g S).toMeasure) ≤ _
    rw [Flow.earlier Y B g S (ha₀.abs.pow n)]
    exact (hmixed R Y S i x F hx (fun z hz => (hS z hz).1) hf hF hFo hY hYp).trans
      (pow_le_pow_left₀ (by positivity) hscale₁ _)
  have hdN : (∫ p, |D p|^n ∂μ) ≤ a^n :=
    (hmixed R T S j y G hy (fun z hz => (hS z hz).2) hg hG hGo hT hBp).trans
      (pow_le_pow_left₀ (by positivity) hscale₁ _)
  have hcov (p : Channel.Data ↥Λ (I ⊕ L)) :
      C p = T.cov g S p.1 p.2 i j x y :=
    (Flow.connected_comm T g S (coord j y) (coord i x) p).trans rfl
  have hcN : (∫ p, |C p|^n ∂μ) ≤ b^n := by
    simp_rw [hcov]
    change (∫ p, |T.cov g S p.1 p.2 i j x y|^n ∂(T.joint g S).toMeasure) ≤ _
    rw [← T.moment_joint]
    exact (hpair R R T S i j x y hx hy hS hd hT hBp hBp).trans
      (pow_le_pow_left₀ (by positivity) hscale₂ _)
  have hc₁ : (∫ p, |C p| ∂μ) ≤ (misses g S x y).toReal := by
    have hm := T.first g S i j x y
    rw [T.moment_joint] at hm
    simp only [pow_one] at hm
    simp_rw [hcov]
    exact (le_mul_of_one_le_left (integral_nonneg fun _ => abs_nonneg _) (by norm_num)).trans hm
  have htr := triple_moment μ (ha₀.comp (Flow.measurable_before (L := L)))
    (Flow.connected_bounded T g S (coord_cont j y) hg)
    (Flow.connected_bounded T g S (coord_cont j y) (coord_cont i x))
    ha ha hb hβ hβ' horder haN hdN hcN hc₁
  change (∫ p, |A p*(C p*D p)| ∂μ) ≤ 4*a*a*b^(1-β)*(misses g S x y).toReal^β
  simpa only [A,C,D,abs_mul,mul_assoc] using htr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root
end
