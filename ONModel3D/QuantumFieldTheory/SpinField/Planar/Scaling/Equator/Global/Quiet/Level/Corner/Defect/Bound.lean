module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Info
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Mix.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform four-region inequality inside one ambient algebra. The
error is the sum of an arbitrarily small multiple of the thickness
and an increment of a bounded increasing function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Defect

open Filter MeasureTheory Set
open Level.Relative
open Corner.Mix
open Corner.Linear (BinaryMix split_small)
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t C D ε b : ℝ}
    {Y V : H →L[ℂ] H}

variable {k l : VonNeumannAlgebra H → ℝ}

structure Test (M P Q Z : VonNeumannAlgebra H) : Prop where
  outer : join Q Z ≤ M
  mono : P ≤ Q
  apart : Apart Q Z
  first : Approximable P
  second : Approximable Q
  probe : Approximable Z
  low : Approximable (join P Z)
  high : Approximable (join Q Z)

/-- An increasing reading on the subalgebras of M. -/
structure Allowance (M : VonNeumannAlgebra H) (k : VonNeumannAlgebra H → ℝ) (ε : ℝ) : Prop where
  nonneg : ∀ A ≤ M, 0 ≤ k A
  mono : ∀ A B, A ≤ B → B ≤ M → k A ≤ k B
  bound : k M ≤ ε

theorem Allowance.add (h : Allowance M k p) (h' : Allowance M l q) :
    Allowance M (fun A => k A + l A) (p + q) :=
  ⟨fun A ha => add_nonneg (h.nonneg A ha) (h'.nonneg A ha),
    fun A B ha hb => add_le_add (h.mono A B ha hb) (h'.mono A B ha hb),
    add_le_add h.bound h'.bound⟩

theorem Allowance.weaken (h : Allowance M k p) (hp : p ≤ q) : Allowance M k q :=
  ⟨h.nonneg,h.mono,h.bound.trans hp⟩

theorem allow_reading (hΩ : ‖Ω‖ = 1) (h : Admissible M x Ω) (hx : reading M x Ω ≤ ε) :
    Allowance M (fun A => reading A x Ω) ε :=
  ⟨fun _ _ => reading_nonneg _ _ hΩ,fun _ _ ha hb => reading_mono (h.mono hΩ hb) hΩ ha,hx⟩

theorem allow_label (M : VonNeumannAlgebra H) (h : 4*‖x‖*‖y‖ ≤ ε) :
    Allowance M (fun A => label A x y) ε :=
  ⟨fun A _ => (label_bound A x y).1,fun _ _ h _ => label_mono h _ _,(label_bound M x y).2.trans h⟩

/-- The condition P, its enlargement Q, and the disjoint probe Z may
vary with t. The coefficient b and allowance k are common to all tests. -/
def Estimate (M : VonNeumannAlgebra H) (x Ω : H) (ε : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ k, Allowance M k ε ∧
    ∀ {P Q Z : VonNeumannAlgebra H}, Test M P Q Z → ∀ t : ℝ, 0 < t →
      chargeAt Ω P Q Z ≤ ENNReal.ofReal (b*t) →
        reading Q x Ω + reading (join P Z) x Ω ≤
          reading (join Q Z) x Ω + reading P x Ω + ε*t + (k (join Q Z) - k P)

private theorem portion (h : BinaryMix M p q (direction x) y Ω)
    (hs : q * cost M y Ω ≤ p * s) (he : ‖x‖^2 * s = ε) (hs' : 0 < s) :
    Estimate M x Ω ε := by
  let r := ‖x‖^2 / p
  have hr : 0 ≤ r := div_nonneg (sq_nonneg _) h.left.le
  have he' : r * p = ‖x‖^2 := div_mul_cancel₀ _ h.left.ne'
  refine ⟨p*s,mul_pos h.left hs',fun A => r * (q * cost A y Ω),?_,?_⟩
  · refine ⟨fun _ _ => mul_nonneg hr (mul_nonneg h.right.le (relative_nonneg _ h.second h.unit)),
      fun A B ha hb => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((h.flip.mono hb).cost_mono ha) h.right.le) hr,?_⟩
    exact (mul_le_mul_of_nonneg_left hs hr).trans_eq (by rw [← mul_assoc,he',he])
  intro P Q Z d t ht hv
  have hi := (h.mono d.outer).super d.first d.second d.probe d.mono d.apart
    (mul_pos (mul_pos h.left hs') ht).le hv
  have hh := mul_le_mul_of_nonneg_left hi hr
  rw [← mul_assoc,he',mul_add r,← mul_assoc r,← mul_assoc r,he',he] at hh
  unfold reading
  linarith only [hh]

theorem prepared_estimate (hΩ : ‖Ω‖ = 1) (hY : Y ∈ M.commutant) (hε : 0 < ε) :
    Estimate M (Y Ω) Ω ε := by
  by_cases hn : Y Ω = 0
  · refine ⟨1,one_pos,fun _ => 0,⟨fun _ _ => le_rfl,fun _ _ _ _ => le_rfl,hε.le⟩,?_⟩
    intro P Q Z d t ht _
    simp [hn,reading_zero,(mul_pos hε ht).le]
  let W := (‖Y Ω‖:ℂ)⁻¹ • Y
  have hw : W ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hY _
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
  obtain ⟨p,q,y,h,hs⟩ := split_small hΩ hw (norm_direction hn) (div_pos hε hp)
  exact portion (x := Y Ω) h hs (mul_div_cancel₀ _ hp.ne') (div_pos hε hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Defect
