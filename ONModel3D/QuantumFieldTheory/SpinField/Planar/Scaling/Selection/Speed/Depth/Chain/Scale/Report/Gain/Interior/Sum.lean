module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Read
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All spatial screens in the moving reverse sum are charged at
the same scale and in their own input laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open MeasureTheory NonGaussian Reference
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (word combine)
open Recovery.Letter (Word)
open Meet.Reading (positive project)
open Meet.Taylor (table kernel direction)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical


open Finset

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {p q : ℕ → Letters A} {κ : ℝ}

def total (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (h : N ≤ s) (t : ℕ) (p : ℕ → Letters A) (f : Word A N → ℝ)
    (g : ℕ → (↥(shell r (s/2) s) → A) → ℝ) :=
  ∑ i ∈ range t, pairing hc (positive (hq i) hκ) s (Spatial.clipped hc hκ hq h f i)
    (remove (p i) (q i) r (s/2) s (g i))

theorem sum_bound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N s t : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε B : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
      (p : ℕ → Letters A) (h : N ≤ s) (f : Word A N → ℝ)
      (g : ℕ → (↥(shell r (s/2) s) → A) → ℝ) {D : ℝ} {a : ℕ},
      N ≤ s/4 → (s:ℝ)/8 ≤ ((s/4:ℕ):ℝ)-N → (s:ℝ)/8 ≤ ((s/2:ℕ):ℝ)-((s/4:ℕ):ℝ) →
      0 ≤ B → (∀ w, |f w| ≤ B) → ε ≤ δ → 0 ≤ D →
      (∀ i < t, Meet.Mixing.second (q i) (shell r (s/2) s) (g i) ≤ D * (1+(s:ℝ))^a) →
      (∀ i < t, K.push (q i) = q (i+1)) →
      (∀ i < t, ∀ j ≥ 4, Tree.Visits ν (q 0).toMeasure id
        (Tree.power (Meet.Terminal.rule hc) i) j ε) →
      (∀ i < t, ∀ j ≥ 4, Tree.Visits ν (q i).toMeasure id (Meet.Terminal.rule hc) j ε) →
      |Temporal.total hc hκ hq h t p f - total hc hκ hq h t p f g| ≤
        t * ((C*D) * (1+(t:ℝ)) * (1+(s:ℝ))^(a+1) * Real.exp (-(c*((s:ℝ)/8))) * B) := by
  obtain ⟨δ,C,c,hδ,hC,hc,hprop⟩ := propagate hν
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A _ _ _ _ r N s t K q κ ε B hK hκ hq p h f g D a hN hg hg' hB hf hε hD hG hs hw hx
  let W := (C*D) * (1+(t:ℝ)) * (1+(s:ℝ))^(a+1) * Real.exp (-(c*((s:ℝ)/8))) * B
  rw [Temporal.total,total,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsum : (∑ _i ∈ range t, W) = (t:ℝ) * W := by rw [sum_const,card_range,nsmul_eq_mul]
  refine (sum_le_sum ?_).trans_eq hsum
  intro i hi
  have hit := mem_range.mp hi
  have he := hprop (t := i) hK hκ hq (p i) h f (g i) hN (by omega) (by omega)
    hg hg' hB hf hε (fun l hl => hs l (hl.trans hit)) (fun l hl => hw l (hl.trans hit))
    (hx i hit)
  let R := Real.exp (-(c*((s:ℝ)/8)))
  refine he.trans ?_
  calc
    _ ≤ C * (1+(t:ℝ)) * (1+(s:ℝ)) * R * B * (D * (1+(s:ℝ))^a) := by
      have hR : 0 < R := Real.exp_pos _
      refine mul_le_mul ?_ (hG i hit) (Real.sqrt_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (Nat.cast_le.mpr hit.le)) hC.le) (by positivity)) hR.le) hB
    _ = W := by unfold W R; rw [pow_succ]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
