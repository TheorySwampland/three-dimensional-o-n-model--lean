module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Sheet
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Second

/-! One threshold per mark for the changes and one per dyadic level for
the static charge. Their Markov costs are uniform in the size of the slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {K R : ℕ} {a B p δ ε : ℝ}

/-- Dyadic levels of the slab. -/
abbrev Level (R : ℕ) := Fin (Nat.log 2 (R+1)+1)

/-- Each static threshold uses the first cell only to encode its width. -/
def first (k : Level R) : Mark R := some ⟨k,⟨0,by positivity⟩⟩

theorem first_injective (R : ℕ) : Function.Injective (first (R := R)) := by
  intro k l h
  exact congrArg Sigma.fst (Option.some.inj h)

theorem first_level (k : Level R) : 2^k.val ≤ R+1 :=
  Tag.cell_count (R := R) ⟨k,⟨0,by positivity⟩⟩

def level (k : Level R) : ℝ := ((2:ℝ)^k.val)^(-(1/64):ℝ)

theorem level_pos (k : Level R) : 0 < level k := by unfold level; positivity

theorem level_sq (k : Level R) : level k * level k = ((2:ℝ)^k.val)^(-(1/32):ℝ) := by
  rw [level,← Real.rpow_add (by positivity)]
  norm_num

theorem level_width (k : Level R) : level k = Control.width (1/32) (first k) := by
  rw [level,Lift.price_dyadic]
  change (((1:ℝ)/2)^k.val)^(1/64:ℝ) = (((1:ℝ)/2)^k.val)^((1/32:ℝ)/2)
  norm_num

theorem sum_level (R : ℕ) (hp : 128 ≤ p) : ∑ k : Level R, level k ^ p ≤ 3 := by
  refine le_trans ?_ (Control.sum_width R (show 4 ≤ (1/32) * p by linarith))
  refine sum_le_sum_of_injOn first (first_injective R).injOn (subset_univ _) ?_
    (fun _ _ _ => Real.rpow_nonneg (Control.width_pos _ _).le _)
  intro k _
  rw [level_width]

/-- Charges at a common stopping time. -/
structure Scores (K R : ℕ) where
  moving : Mark R → Record K → ℝ
  phase : Level R → Record K → ℝ
  moving_nonneg : ∀ I ξ, 0 ≤ moving I ξ
  phase_nonneg : ∀ k ξ, 0 ≤ phase k ξ

namespace Scores

variable (X : Scores K R) (hp : 0 < p) (δ : ℝ) (ha : 0 < a) {T : Schatten.Tree (Record K)}

def tests : Threshold (Mark R ⊕ Level R) K :=
  (Control.sheet hp one_ne_zero (fun I => a/100 * Control.width δ I) (Control.width δ)
    (fun I => mul_pos (by positivity) (Control.width_pos δ I)) (Control.width_pos δ)
    X.moving X.moving_nonneg).mix
  (Control.sheet hp one_ne_zero (fun k => a/100 * level k) level
    (fun k => mul_pos (by positivity) (level_pos k)) level_pos X.phase X.phase_nonneg)

theorem cost (hδ : 4 ≤ δ*p) (hp' : 128 ≤ p) (hε : 0 ≤ ε) :
    (X.tests hp δ ha).cost ε ≤ 6 * ε^p := by
  rw [tests,Threshold.cost_mix,Control.cost_sheet _ _ _ _ _ _ _ _ hε,
    Control.cost_sheet _ _ _ _ _ _ _ _ hε]
  have h₁ := Real.rpow_nonneg hε p
  linarith only [mul_le_mul_of_nonneg_left (Control.sum_width R hδ) h₁,
    mul_le_mul_of_nonneg_left (sum_level R hp') h₁]

theorem bound (h : (X.tests hp δ ha).Bounded T B) (I : Mark R) :
    T.moment p (X.moving I) ≤ a/100 * B * I.size^δ := by
  have h₁ : T.moment p (X.moving I) ≤ B^1 *
      (a/100 * Control.width δ I * Control.width δ I) := h (.inl I)
  rw [pow_one,mul_assoc (a/100),Control.width_mul] at h₁
  exact h₁.trans_eq (by ring)

theorem better (h₁ : ∀ I, T.moment p (X.moving I) ≤ ε * (a/100) * B * I.size^δ)
    (h₂ : ∀ k, T.moment p (X.phase k) ≤ ε * (a/100) * B * ((2:ℝ)^k.val)^(-(1/32):ℝ)) :
    (X.tests hp δ ha).Better T B ε := by
  rintro (I | k)
  · change T.moment p (X.moving I) ≤ ε * B^1 *
      (a/100 * Control.width δ I * Control.width δ I)
    rw [pow_one,mul_assoc (a/100),Control.width_mul]
    exact (h₁ I).trans_eq (by ring)
  · change T.moment p (X.phase k) ≤ ε * B^1 * (a/100 * level k * level k)
    rw [pow_one,mul_assoc (a/100),level_sq]
    exact (h₂ k).trans_eq (by ring)

end Scores

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
