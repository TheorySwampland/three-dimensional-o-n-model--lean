module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Zero.Prior

/-! The two low orders with a small Schatten norm on the ordinary region, and
higher orders with a small Hilbert–Schmidt norm per ordinary slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R r : ℕ} {A s w u K : ℝ} {p t : ℤ} {J : Type} [Fintype J] [DecidableEq J]
  {S : J → Finset Site} {T : Finset J}
  (h : Prior i j ν A K R r) (hh : Region s w A R r p)

namespace Prior

theorem positive (h : Prior i j ν A K R r) : 1 ≤ K := by linarith [h.large,h.cost]

include h hh

theorem pure (hν : IsReflectionPositiveState ν.toMeasure)
    (h₂ : 2 ≤ Fintype.card J) (h₃ : Fintype.card J ≤ 3)
    (d : J → Prop) [DecidablePred d] (hd : ∃ a, d a) (hd' : ∃ a, ¬d a)
    (hS : ∀ a, S a ⊆ core (slab s w R) A R r p) :
    Cross (13/4) (bend d (clip (slab s w R) S (baseJet i j ν R))) ((r:ℝ)^(-500:ℝ)) := by
  obtain ⟨C,hC,hC',h'⟩ := h.signed
  intro _
  refine (h'.shift hν hh.range.1 hh.range.2 h₂ h₃ d hd hd'
    (fun a _ hx => hh.shift_first (hS a hx))).trans ?_
  have hr₀ := zero_lt_one.trans_le hh.order'
  refine (mul_le_mul_of_nonneg_right hC' (by positivity :
    (0:ℝ) ≤ ((r:ℝ)^(3-A))^(1/50:ℝ))).trans ?_
  rw [← Real.rpow_mul hr₀.le,mul_comm,← Real.rpow_add_one hr₀.ne']
  exact Real.rpow_le_rpow_of_exponent_le hh.order' (by linarith [h.large])

theorem full (hν : IsReflectionPositiveState ν.toMeasure)
    (h₂ : 2 ≤ Fintype.card J) (h₃ : Fintype.card J ≤ 3)
    (d : J → Prop) [DecidablePred d] (hd : ∃ a, d a) (hd' : ∃ a, ¬d a)
    (hS : ∀ a, S a ⊆ ahead (slab s w R) A R r p) :
    Cross (13/4) (bend d (clip (slab s w R) S (baseJet i j ν R))) r := by
  obtain ⟨C,_,hC',h'⟩ := h.signed
  have hR₁ := hh.range.1.trans hh.range.2
  have hd₀ : 0 < ⌈length A R r⌉₊ :=
    Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; linarith [hh.length_one])
  intro _
  refine (h'.shift hν hR₁ le_rfl h₂ h₃ d hd hd'
    (fun a _ hx => hh.shift (hS a hx) hd₀)).trans ?_
  simpa using hC'

omit hh in
theorem thin (hν : IsReflectionPositiveState ν.toMeasure) (hR : 2 ≤ R) (hw : w ≤ 1/8)
    (hu : 0 ≤ u) (h₂ : 2 ≤ Fintype.card J) (h₃ : Fintype.card J ≤ 3)
    (d : J → Prop) [DecidablePred d] (hd : ∃ a, d a) (hd' : ∃ a, ¬d a)
    (a : J) (hi : ∀ x ∈ S a, x 0 ∈ levels t u R) :
    Cross 4 (bend d (clip (slab s w R) S (baseJet i j ν R))) (2*r*u^(1/4:ℝ)) := by
  obtain ⟨C,_,hC',h'⟩ := h.signed
  intro _
  refine (h'.marked hν hR hw hu h₂ h₃ d hd hd' a hi).trans ?_
  gcongr

theorem square (hν : IsReflectionPositiveState ν.toMeasure)
    (h₄ : 4 ≤ Fintype.card J) (hr : Fintype.card J ≤ 2*r)
    (hs : Fits (slab s w R) A R r p S T) :
    rect S (baseJet i j ν R) ≤ (r:ℝ)^(-500*Fintype.card J + K*T.card) :=
  (hs.le hh hν).trans (h.high J h₄ hr T)

theorem band (hν : IsReflectionPositiveState ν.toMeasure)
    (h₄ : 4 ≤ Fintype.card J) (hr : Fintype.card J ≤ 2*r)
    (hs : Fits (slab s w R) A R r p S T)
    (hu : 0 ≤ u) (a : J) (hi : ∀ x ∈ S a, x 0 ∈ levels t u R) :
    rect S (baseJet i j ν R) ≤ (r:ℝ)^(-500*Fintype.card J + K*(T.card+1)) * Real.sqrt u := by
  refine (hs.average hh hν a hu hi).trans
    ((mul_le_mul_of_nonneg_left (h.high J h₄ hr T) (Real.sqrt_nonneg _)).trans ?_)
  rw [Real.sqrt_mul hu,Real.sqrt_eq_rpow ((r:ℝ)^(A-2)),← Real.rpow_mul (Nat.cast_nonneg _),
    mul_assoc,← Real.rpow_add (zero_lt_one.trans_le hh.order'),mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hh.order' ?_)
    (Real.sqrt_nonneg _)
  linarith [h.cost,h.large]

end Prior

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
