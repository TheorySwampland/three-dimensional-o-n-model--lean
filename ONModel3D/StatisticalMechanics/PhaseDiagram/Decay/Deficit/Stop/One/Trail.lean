module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Reply

/-! The exact non-quadratic part in a column with an additional signal. The pure part is
kept to all orders, as in the discrete remainder of work/deficit.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record sign)

namespace Pair

variable {J : Type} [DecidableEq J] (p : Finset J → Prop) [DecidablePred p]

/-- The pure extra-signal correction. The first multiplier vanishes to order two. -/
def correction (θ : ℝ) (d Γ X : Series J ℝ) : Series J ℝ :=
  (factor p θ d - 1 + const θ * cut p d) * Γ + const θ * (factor p θ d - 1) * X +
    driftOf p d Γ X

theorem correction_eq (θ : ℝ) (d Γ X : Series J ℝ) :
    correction p θ d Γ X = factor p θ d * (Γ + const θ * X) - Γ -
      const θ * noiseOf p d Γ X + driftOf p d Γ X := by
  rw [correction,noiseOf]
  ring

/-- Subtracting the pure correction leaves the expression of `Walk.column_observe`. -/
theorem split_correction {ρ m σ : ℝ} (hρ : ρ = m + σ) (θ : ℝ)
    (M Mu Mv N Nu Nv Z : Series J ℝ) :
    let Γ := corrected p M N
    let H := noiseTerm p ρ M (Mu+Mv) N (Nu+Nv)
    Z - Γ - const θ * H + flux p (slope ρ M (Mu+Mv)) Γ H -
        correction p θ (slope σ M Mv) Γ (additive p σ M N Nv) =
      Z - restStep p θ σ M Mv N Nv -
        (const θ * (additive p m M N Nu - cut p (slope m M Mu) * Γ) -
          (driftOf p (slope ρ M (Mu+Mv)) Γ (additive p ρ M N (Nu+Nv)) -
           driftOf p (slope σ M Mv) Γ (additive p σ M N Nv))) := by
  intro Γ H
  have h : H = noiseOf p (slope ρ M (Mu+Mv)) Γ (additive p ρ M N (Nu+Nv)) := rfl
  rw [correction_eq,restStep,h]
  unfold Γ flux driftOf noiseOf
  rw [hρ,additive_add,slope_add,cut_add]
  ring

end Pair

namespace Walk

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
  (Q : V → Ω → ℝ) (F : Ω → ℝ) (k : Fin K) (ξ : Record K) (v : Ω → ℝ)

/-- The numerator due solely to the extra signal. -/
def extraForm : Pair.Form V :=
  fun a b => T.readForm Q (fun ω => v ω * F ω) k.val ξ a b -
    const (T.mean k.val ξ v) * T.readForm Q F k.val ξ a b

def pureTrail (a : Entry V) : ℝ :=
  Pair.correction Table.Partition.Pure (T.strength k ξ) (T.responses Q k ξ v a (blank V))
    (T.readForm Q F k.val ξ a (blank V)) (T.extraForm Q F k ξ v a (blank V)) univ

def mixedTrail (a : Entry V) : ℝ :=
  T.trail Q F (sign (ξ k) - T.drift k ξ) k ξ a + T.mainTrail Q F k ξ a -
    T.pureTrail Q F k ξ v a

/-- The identity before evaluation at the entire set of slots. -/
def mixedForm : Pair.Form V := fun a b =>
  T.readForm Q F (k.val+1) ξ a b - T.readForm Q F k.val ξ a b -
    const (T.strength k ξ) * T.glowForm Q F k ξ a b +
    Pair.flux Table.Partition.Pure (T.reports Q k ξ a b) (T.readForm Q F k.val ξ a b)
      (T.glowForm Q F k ξ a b) -
    Pair.correction Table.Partition.Pure (T.strength k ξ) (T.responses Q k ξ v a b)
      (T.readForm Q F k.val ξ a b) (T.extraForm Q F k ξ v a b)

variable {Q F k ξ v}

theorem extraForm_blank (hQ : ∀ x, Tame μ (Q x)) (hF : Tame μ F) (hv : Tame μ v) (a : Entry V) :
    T.extraForm Q F k ξ v a (blank V) univ = T.extraRead Q F k ξ v a := by
  rw [extraForm,Series.sub_apply,const_mul_apply]
  exact congrArg₂ (· - ·) (T.read_blank hQ (hv.mul hF) k.val ξ a)
    (congrArg (T.mean k.val ξ v * ·) (T.read_blank hQ hF k.val ξ a))

theorem mixedForm_blank (hQ : ∀ x, Tame μ (Q x)) (hF : Tame μ F)
    (hm : T.mass k.val ξ ≠ 0) (v : Ω → ℝ) (a : Entry V) :
    T.mixedForm Q F k ξ v a (blank V) univ = T.mixedTrail Q F k ξ v a := by
  have h₁ (l) := T.read_blank hQ hF l ξ a
  simp only [Pair.value] at h₁
  rw [mixedForm,Series.sub_apply,Series.add_apply,Series.sub_apply,Series.sub_apply,
    const_mul_apply,mainTrail_eq T Q F hm,h₁,h₁,mixedTrail,trail,glow_blank,pureTrail]
  unfold strength kick Pair.value
  ring

theorem trail_live (S : Low.Stop T) (hl : k.val < S.time ξ) (v : Ω → ℝ) (a : Entry V) :
    T.trail Q F (S.chance.noise k ξ) k ξ a =
      -T.mainTrail Q F k ξ a + T.pureTrail Q F k ξ v a + T.mixedTrail Q F k ξ v a := by
  rw [S.noise_live hl,mixedTrail]
  ring

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
