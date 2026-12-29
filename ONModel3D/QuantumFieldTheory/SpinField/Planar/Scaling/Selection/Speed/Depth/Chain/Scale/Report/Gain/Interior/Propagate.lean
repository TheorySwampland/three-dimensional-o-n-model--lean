module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Remove
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Remote
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Screen an arbitrary outer contribution after any number of finite
posterior steps. Compare the two cutoff radii through the same full
posterior in the current law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open MeasureTheory NonGaussian Reference
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (word combine)
open Recovery.Letter (Word)
open Meet.Reading (positive project)
open Meet.Taylor (table kernel direction)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical


open Meet.Reading (Hilbert)

private theorem tail_le {B C c c' : ℝ} {u v s : ℕ}
    (hC : 0 < C) (hB : 0 ≤ B) (hc : 0 < c) (hc' : c ≤ c')
    (h : u ≤ s) (hg : (s:ℝ)/8 ≤ (u:ℝ) - v) :
    C * (1+(u:ℝ)) * Real.exp (-(c'*((u:ℝ)-v))) * B ≤
      C * ((1+(s:ℝ)) * Real.exp (-(c*((s:ℝ)/8))) * B) := by
  rw [← mul_assoc C _ B,← mul_assoc]
  have hd := mul_le_mul hc' hg (by positivity) (hc.le.trans hc')
  have he := Real.exp_le_exp.mpr (neg_le_neg hd)
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Nat.cast_le.mpr h)) hC.le)
    he (Real.exp_nonneg _) (by positivity)) hB

theorem propagate {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N m n s t : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε B : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
      (p : Letters A) (h : N ≤ s) (f : Word A N → ℝ) (g : (↥(shell r n s) → A) → ℝ),
      N ≤ m → m ≤ n → n ≤ s → (s:ℝ)/8 ≤ (m:ℝ)-N → (s:ℝ)/8 ≤ (n:ℝ)-m →
      0 ≤ B → (∀ w, |f w| ≤ B) → ε ≤ δ →
      (∀ i < t, K.push (q i) = q (i+1)) →
      (∀ i < t, ∀ j ≥ 4, Tree.Visits ν (q 0).toMeasure id
        (Tree.power (Meet.Terminal.rule hc) i) j ε) →
      (∀ j ≥ 4, Tree.Visits ν (q t).toMeasure id (Meet.Terminal.rule hc) j ε) →
      let F := Spatial.clipped hc hκ hq h f t
      let hq' := positive (hq t) hκ
      |Variation.variation p hq' (Critical.Cut.box_subset (Tree.le_combine s r))
        (Meet.Terminal.support hc s) F - pairing hc hq' s F (remove p (q t) r n s g)| ≤
        C * (1+(t:ℝ)) * (1+(s:ℝ)) * Real.exp (-(c*((s:ℝ)/8))) * B *
          Meet.Mixing.second (q t) (shell r n s) g := by
  obtain ⟨δ,U,u,hδ,hU,hu,hsp⟩ := Spatial.approximation hν
  obtain ⟨η,V,v,hη,hV,hv,ho⟩ := discard hν
  let c := min u v
  have hc : 0 < c := lt_min hu hv
  refine ⟨min δ η,4*U+V,c,lt_min hδ hη,by positivity,hc,?_⟩
  intro A _ _ _ _ r N m n s t K q κ ε B hK hκ hq p h f g hNm hm hn hg hg' hB hf hε hs hw hx F hq'
  let W := (1+(s:ℝ)) * Real.exp (-(c*((s:ℝ)/8))) * B
  have hW : 0 ≤ W := by unfold W; positivity
  let G := Spatial.tower (fun i => positive (hq i) hκ)
    ((Hilbert.tests (q 0)).expand (box N) f) t hs
  let X (j : ℕ) (hj : N ≤ j) :=
    (Hilbert.tests (q t)).expand (box j) (Spatial.clipped hK hκ hq hj f t)
  have hX (j : ℕ) (h₁ : m ≤ j) (h₂ : j ≤ s) :
      ‖G - X j (hNm.trans h₁)‖ ≤ t * (U*W) := by
    have hgap : (s:ℝ)/8 ≤ (j:ℝ) - N := hg.trans (sub_le_sub (Nat.cast_le.mpr h₁) le_rfl)
    have hr := hsp hK hκ hq (hNm.trans h₁) f hs hB hf
      (hε.trans (min_le_left _ _)) (fun i hi hj => hw i hi j (by omega))
    exact hr.trans (mul_le_mul_of_nonneg_left
      (tail_le hU hB hc (min_le_left u v) h₂ hgap) (Nat.cast_nonneg _))
  have hdiff : ‖X s h - X m hNm‖ ≤ t * (U*W) + t * (U*W) := by
    calc
      _ = ‖(G - X m hNm) - (G - X s h)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans
        (add_le_add (hX m le_rfl (hm.trans hn)) (hX s (hm.trans hn) le_rfl))
  let F₀ := Spatial.clipped hK hκ hq hNm f t
  have hb : ∀ x, |F₀ x| ≤ B :=
    Variation.bound hκ hq (Critical.Cut.box_subset (Tree.le_combine m r))
      (Meet.Terminal.support hK m) (fun x => f (project (Critical.Cut.box_subset hNm) x))
      (fun _ => hf _) t
  have he := ho hK hq' p hm hn F F₀ g
    (fun hj => Meet.Separation.relax (hx n (by omega)) (hε.trans (min_le_right _ _))) hB hb
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  refine (add_le_add (mul_le_mul_of_nonneg_left hdiff zero_le_two)
    (tail_le hV hB hc (min_le_right u v) hn hg')).trans ?_
  calc
    _ ≤ 2 * ((t:ℝ) * (U*W) + t * (U*W)) + V*W + (4*U + V*t)*W :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by unfold W; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
