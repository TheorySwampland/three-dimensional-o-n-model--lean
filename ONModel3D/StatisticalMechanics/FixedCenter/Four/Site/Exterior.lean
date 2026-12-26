module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Parts
import Mathlib.Tactic

/-! Factorization of the sign averages for the two axes. All remaining
terms are invariant under the two sign groups. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory Moderate
open Moderate.Site (sliceLaw)
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj continuous_spinProj)
open Large.Sign (flip flip_hidden flip_other Blind)

variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {I : Type}

include hab in
theorem flip_comm (ε δ : I → ℤˣ) (τ : I → Spin N) :
    flip b δ (flip a ε τ) = flip a ε (flip b δ τ) := by
  funext i
  refine Subtype.ext (PiLp.ext fun k => ?_)
  by_cases hk : k = a
  · subst k
    rw [flip_other _ _ _ hab, flip_hidden, flip_hidden, flip_other _ _ _ hab]
  rw [flip_other _ _ _ hk]
  by_cases hb : k = b
  · subst k
    rw [flip_hidden, flip_hidden, flip_other _ _ _ hk]
  rw [flip_other _ _ _ hb, flip_other _ _ _ hb, flip_other _ _ _ hk]

theorem proj_flip {k : Fin N} (hk : k = a ∨ k = b) (ε : I → ℤˣ) (τ : I → Spin N) (i : I) :
    spinProj a b (flip k ε τ i) = spinProj a b (τ i) := by
  refine Subtype.ext (PiLp.ext fun j => ?_)
  exact flip_other ε τ i (show j.val ≠ k by
    rcases hk with rfl | rfl
    · exact j.property.1
    · exact j.property.2)

theorem planar_flip {k : Fin N} (ε : I → ℤˣ) (τ : I → Spin N) (i : I) :
    planar a b (flip k ε τ i) = planar a b (τ i) := by
  have he (l : Fin N) : (flip k ε τ i).val l ^ 2 = (τ i).val l ^ 2 := by
    by_cases hl : l = k
    · subst l
      rw [flip_hidden, mul_pow, Large.Sign.unit_sq, one_mul]
    rw [flip_other _ _ _ hl]
  rw [planar, planar, he, he]

variable [Fintype I] [DecidableEq I]

theorem integral_factors (S : Finset I) (σ : I → Spin N)
    {G A B : (I → Spin N) → ℝ} (hG : Continuous G) (hA : Continuous A) (hB : Continuous B)
    (hGa : Blind a G) (hGb : Blind b G) (hAb : Blind b A) (hBa : Blind a B) :
    ∫ τ, G τ * A τ * B τ ∂sliceLaw hab S σ =
      ∫ τ, G τ * Large.Sign.average a A τ * Large.Sign.average b B τ ∂sliceLaw hab S σ := by
  have h : Continuous fun τ => G τ * A τ * B τ := (hG.mul hA).mul hB
  rw [← integral_second hab S σ h, ← Moderate.Site.integral_average hab S σ
    (Large.Sign.continuous_average (a := b) h)]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  have hq : Blind b (fun τ => G τ * A τ) := fun δ η => congrArg₂ (· * ·) (hGb δ η) (hAb δ η)
  have h1 (η : I → Spin N) : Large.Sign.average b (fun τ => G τ * A τ * B τ) η =
      G η * A η * Large.Sign.average b B η := Large.Sign.average_mul hq η
  change Large.Sign.average a (Large.Sign.average b (fun τ => G τ * A τ * B τ)) τ = _
  rw [show Large.Sign.average b (fun τ => G τ * A τ * B τ) = _ from funext h1]
  simp only [Large.Sign.average, hGa _ _, flip_comm hab, hBa _ _, ← Finset.sum_mul,
    ← Finset.mul_sum]
  ring

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  (β : ℝ) (p : Site →+ T) (s : ℝ) (x : T)

theorem base_blind {k : Fin N} (hk : k = a ∨ k = b) :
    Blind k (base β p s x a b) := by
  intro ε τ
  simp only [base, Large.Plane.visibleExchange, proj_flip hk, Moderate.Site.others, planar_flip]

theorem continuous_base (a b : Fin N) : Continuous (base β p s x a b) := by
  have hp (i : Vertex T) : Continuous fun τ : Vertex T → Spin N => (spinProj a b (τ i)).val :=
    continuous_subtypeVal.comp ((continuous_spinProj a b).comp (continuous_apply i))
  exact (continuous_finsetSum _ fun e _ => continuous_const.mul
    ((hp (source e)).inner (𝕜 := ℝ) (hp (sink p e)))).add (Moderate.Site.continuous_others _ _ _ _)

def common (a b : Fin N) (t : Spin N) (τ : Vertex T → Spin N) : ℝ :=
  2 * Real.exp (base β p s x a b τ + localTerm a b s (τ (.inl x)) t)

theorem common_blind {k : Fin N} (hk : k = a ∨ k = b) (t : Spin N) :
    Blind k (common β p s x a b t) := by
  intro ε τ
  rw [common, common, base_blind β p s x hk]
  simp only [localTerm, gap, proj_flip hk]

theorem continuous_common (a b : Fin N) (t : Spin N) : Continuous (common β p s x a b t) := by
  have hp : Continuous fun τ : Vertex T → Spin N => (spinProj a b (τ (.inl x))).val :=
    continuous_subtypeVal.comp ((continuous_spinProj a b).comp (continuous_apply _))
  exact continuous_const.mul ((continuous_base β p s x a b).add
    ((hp.inner (𝕜 := ℝ) continuous_const).add continuous_const)).rexp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
