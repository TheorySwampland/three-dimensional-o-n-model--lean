module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Tail

/-! Even when a retained signal depends on the last report, the pure correction is
quadratic in the low operator cost. This bound is uniform in the maximum order. See
work/deficit.md, discrete remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)

open scoped Classical

variable {V : Type} {P : Form V → ℝ → Prop} {D Γ X : Form V} {J : ℕ} {u c θ : ℝ}

/-- The cut drift after separating the additive input. -/
def secondOrder (D Γ X : Form V) :=
  lowForm D * (X - lowForm D * Γ) +
    scalar (1/2) * ((lowForm D * lowForm D - lowForm (D^2)) * Γ)

/-- Exact at orders through J on both sides. -/
def finiteResidual (J : ℕ) (θ : ℝ) (D Γ X : Form V) :=
  let A := exponent θ D
  (remainder θ D + tail (2*J) A) * Γ + (scalar θ * (A + tail (2*J) A)) * X +
    secondOrder D Γ X

theorem secondOrder_eq (h₀ : ∀ a b, D a b ∅ = 0) (Γ X : Form V) (a b : Entry V) :
    secondOrder D Γ X a b = driftOf Table.Partition.Pure (D a b) (Γ a b) (X a b) := by
  simp only [secondOrder,lowForm,scalar,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,
    driftOf,noiseOf,quadratic_form (h₀ a b),cut_square (h₀ a b)]

theorem finiteResidual_eq (h₀ : ∀ a b, D a b ∅ = 0) (θ : ℝ) (Γ X : Form V)
    (a b : Entry V) (ha : a.1 ≤ J) (hb : b.1 ≤ J) :
    value (finiteResidual J θ D Γ X) a b = value (residual θ D Γ X) a b := by
  let A := exponent θ D
  have ht (S : Finset (Walk.Joint a b)) :
      (1 + A + tail (2*J) A : Form V) a b S = factor Table.Partition.Pure θ (D a b) S :=
    (tail_exact (exponent_empty h₀ θ a b) ha hb S).trans (congrFun (expo_exponent h₀ θ a b) S)
  have h₁ : ((remainder θ D + tail (2*J) A) * Γ) a b univ =
      ((factor Table.Partition.Pure θ (D a b) - 1 + const θ * cut Table.Partition.Pure (D a b)) *
        Γ a b : Series _ ℝ) univ := by
    refine Series.mul_congr (fun S _ => ?_) fun _ _ => rfl
    rw [Series.add_apply,Series.sub_apply,← ht]
    simp only [Pi.add_apply,Pi.one_apply,Series.add_apply]
    have hA : A a b = remainder θ D a b - const θ * cut Table.Partition.Pure (D a b) := rfl
    rw [hA,Series.sub_apply]
    ring
  have h₂ : ((scalar θ * (A + tail (2*J) A)) * X : Form V) a b univ =
      (const θ * (factor Table.Partition.Pure θ (D a b) - 1) * X a b : Series _ ℝ) univ := by
    refine Series.mul_congr (fun S _ => ?_) fun _ _ => rfl
    simp only [Pi.mul_apply,scalar,const_mul_apply,Series.sub_apply,← ht,
      Pi.add_apply,Pi.one_apply,Series.add_apply]
    ring
  simp only [value,finiteResidual,residual,correction,Pi.add_apply,Series.add_apply,
    secondOrder_eq h₀]
  exact congrArg (· + driftOf Table.Partition.Pure (D a b) (Γ a b) (X a b) univ)
    (congrArg₂ (· + ·) h₁ h₂)

/-- The bounded operator estimate, for both scalar and paired tables. -/
theorem Price.residual (h : Price P D J u) (hD : Natural D) (h₀ : ∀ a b, D a b ∅ = 0)
    (hΓ : Natural Γ) (hX : Natural X) (hθ : |θ| ≤ 2) (hu : 0 ≤ u) (hs : u ≤ 1/10000)
    (hc : 0 ≤ c) (h₁ : P Γ c) (h₂ : P X (u*c)) :
    P (Pair.residual θ D Γ X) (10000*u^2*c) := by
  refine h.congr (F := finiteResidual J θ D Γ X) ?_ (finiteResidual_eq h₀ θ Γ X)
  obtain ⟨ht,ht'⟩ := h.tails hD h₀ hθ hu hs
  have hL := h.acts_low hD h₀ hu
  have hA := hL.apply hΓ h₁ hc
  have hB := hL.apply (hX.sub (hL.natural.mul hΓ)) (h.sub h₂ hA) (by positivity)
  have hC := h.scale (1/2) ((h.minus (Price.times hL hL) (h.acts_square hD h₀ hu)).apply hΓ h₁ hc)
  refine h.mono (h.add (h.add (ht.apply hΓ h₁ hc) (ht'.apply hX h₂ (by positivity))) (h.add hB hC)) ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  nlinarith [mul_nonneg (sq_nonneg u) hc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end
