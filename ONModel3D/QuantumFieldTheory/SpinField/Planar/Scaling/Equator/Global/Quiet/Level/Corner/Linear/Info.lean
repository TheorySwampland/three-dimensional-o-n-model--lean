module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Limit
import Mathlib.Tactic.Linarith

/-! The four-term relative entropy inequality for two positive parts
of the vacuum. Only one factor in each information reading is finite.
The other factors need separate approximations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear

open Filter MeasureTheory Set
open Level.Relative
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z Ω : H} {p q s t : ℝ}

open scoped ENNReal

theorem BinaryMix.info (h : BinaryMix (join F A) p q x y Ω)
    (hf : Factor F) (ha : Approximable A) (hd : Apart F A) :
    p * mutualInfo x F A + q * mutualInfo y F A = mutualInfo Ω F A +
      p * (cost (join F A) x Ω - cost F x Ω - cost A x Ω) +
      q * (cost (join F A) y Ω - cost F y Ω - cost A y Ω) := by
  obtain ⟨S,hs⟩ := ha
  have he := hs.adjoin F Ω
  have hA := h.mono (le_join_right _ _)
  have ht := ((hs.inner x).mutual_tendsto h.first hf hd).const_mul p
  have hu := ((hs.inner y).mutual_tendsto h.second hf hd).const_mul q
  have hv := (hs.inner Ω).mutual_tendsto h.unit hf hd
  have hx := (((h.tendsto he).sub_const (cost F x Ω)).sub
    (hA.tendsto (hs.inner Ω))).const_mul p
  have hy := (((h.flip.tendsto he).sub_const (cost F y Ω)).sub
    (hA.flip.tendsto (hs.inner Ω))).const_mul q
  refine tendsto_nhds_unique_of_eventuallyEq (ht.add hu) ((hv.add hx).add hy) ?_
  exact Eventually.of_forall fun n => (h.mono (he.subset n)).finite_info hf
    (hs.factor n) (hd.mono le_rfl (hs.subset n))

theorem BinaryMix.cost_mono (h : BinaryMix M p q x y Ω) (hle : N ≤ M) :
    cost N x Ω ≤ cost M x Ω :=
  relative_mono hle h.first h.unit h.finite.1

private theorem trial_bound (h : BinaryMix (join Q Z) p q x y Ω)
    (hp : Approximable P) (hq : Approximable Q) (hpq : P ≤ Q) (hd : Apart Q Z)
    (hf : Factor F) (hl : F ≤ Z) {c : ℝ} (hc : 0 ≤ c)
    (hv : chargeAt Ω P Q Z ≤ ENNReal.ofReal c) :
    p * (cost Q x Ω + cost (join P F) x Ω - cost (join Q F) x Ω - cost P x Ω) ≤
      c + q * (cost (join Q Z) y Ω - cost P y Ω) := by
  have he : Apart F Q := hd.symm.mono hl le_rfl
  have h₁ : mutualInfo Ω F Q - mutualInfo Ω F P ≤ c :=
    (ENNReal.ofReal_le_ofReal_iff hc).mp ((change_le hf hl Ω P Q).trans hv)
  have h₂ : join F Q ≤ join Q Z := join_le.mpr ⟨hl.trans (le_join_right ..),le_join_left ..⟩
  have h₃ : join F P ≤ join Q Z := (join_mono le_rfl hpq).trans h₂
  have h₄ := (h.mono h₃).info hf hp (he.mono le_rfl hpq)
  have h₅ := (h.mono h₂).info hf hq he
  have h₆ := mul_le_mul_of_nonneg_left (hf.mutual_mono h.first hpq he) h.left.le
  have h₇ := mul_le_mul_of_nonneg_left (hf.mutual_mono h.second hpq he) h.right.le
  have h₈ := mul_le_mul_of_nonneg_left (h.flip.cost_mono h₂) h.right.le
  have h₉ := mul_le_mul_of_nonneg_left
    ((h.flip.mono h₃).cost_mono (le_join_right ..)) h.right.le
  have h₀ := mul_le_mul_of_nonneg_left
    ((h.flip.mono (le_join_left ..)).cost_mono hpq) h.right.le
  rw [join_comm P F,join_comm Q F]
  linarith only [h₀,h₁,h₄,h₅,h₆,h₇,h₈,h₉]

/-- A small vacuum charge bounds the failure of the four-term inequality.
The correction involves only an ordinary entropy increment of the other
part of the vacuum. -/
theorem BinaryMix.super (h : BinaryMix (join Q Z) p q x y Ω)
    (hp : Approximable P) (hq : Approximable Q) (hz : Approximable Z)
    (hpq : P ≤ Q) (hd : Apart Q Z) {c : ℝ} (hc : 0 ≤ c)
    (hv : chargeAt Ω P Q Z ≤ ENNReal.ofReal c) :
    p * (cost Q x Ω + cost (join P Z) x Ω - cost (join Q Z) x Ω - cost P x Ω) ≤
      c + q * (cost (join Q Z) y Ω - cost P y Ω) := by
  obtain ⟨S,hs⟩ := hz
  have h₁ := (h.mono (join_mono hpq le_rfl)).tendsto (hs.adjoin P Ω)
  have h₂ := h.tendsto (hs.adjoin Q Ω)
  refine le_of_tendsto ((((h₁.const_add (cost Q x Ω)).sub h₂).sub_const (cost P x Ω)).const_mul p) ?_
  exact Eventually.of_forall fun n => trial_bound h hp hq hpq hd
    (hs.factor n) (hs.subset n) hc hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear
