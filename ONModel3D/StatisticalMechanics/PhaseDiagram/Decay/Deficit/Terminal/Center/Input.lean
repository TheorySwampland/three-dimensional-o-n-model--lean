module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction.Record

/-! Pointwise inputs for the last change of center, slow/fold.md (12), (13).
The same scalar cost bounds each exceptional or distinguished position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center

open Finset MeasureTheory Table.Partition
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {s w A M C u γ : ℝ} {R r : ℕ} {p t : ℤ} {D : Finset Site}
  {E H F : (SpinConfiguration N → ℝ) → ℝ}

structure Input (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (s w A M : ℝ) (R r : ℕ) (p : ℤ) (E H F : (SpinConfiguration N → ℝ) → ℝ) : Prop where
  state : IsReflectionPositiveState ν.toMeasure
  region : Region s w A R r p
  prior : Prior i j ν A M R r
  marked : Distinct i j ν A R r p (slab s w R) M E F
  bands : Correction.Bands (ahead (slab s w R) A R r p) R
    (Deficit.state ν.toMeasure) E H (signalAt i j ν R) ((r:ℝ)^M)
  ordinary : Correction.Ordinary r (Deficit.state ν.toMeasure) E H
    (scaled i j ν R (core (slab s w R) A R r p))
  low : Correction.CoreSmall r H (scaled i j ν R (core (slab s w R) A R r p))
  linear : LinearOn F (signalAt i j ν R)
  zero : F (fun _ => 0) = 0
  mass : |F (fun _ => 1)| ≤ 1

theorem larger_prior (h : Prior i j ν A C R r) (hr : 1 ≤ r) (hc : C ≤ M) :
    Prior i j ν A M R r := by
  refine ⟨h.large,h.cost.trans hc,h.signed,fun J _ _ h₄ hj T => (h.high J h₄ hj T).trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr)
    (add_le_add_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) _)

theorem larger_marked (h : Distinct i j ν A R r p D C E F) (hr : 1 ≤ r) (hc : C ≤ M) :
    Distinct i j ν A R r p D M E F := by
  intro k hk hk' T X hx a t u hu hu' hi
  exact (h k hk hk' T X hx a t u hu hu' hi).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr)
      (add_le_add_right (mul_le_mul_of_nonneg_right hc (by positivity)) _)) (Real.sqrt_nonneg _))

theorem larger_bands (h : Correction.Bands D R (state ν.toMeasure) E H (signalAt i j ν R)
    ((r:ℝ)^C)) (hr : 1 ≤ r) (hc : C ≤ M) :
    Correction.Bands D R (state ν.toMeasure) E H (signalAt i j ν R) ((r:ℝ)^M) := by
  intro J _ _ h₃ X hx t u hu hu' a hi
  have hu₀ := (by positivity : (0:ℝ) ≤ 1/R).trans hu
  have he := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hr : (1:ℝ) ≤ r) hc) (by positivity : 0 ≤ u^(1/8:ℝ))
  obtain ⟨h₁,h₂⟩ := h J h₃ X hx t u hu hu' a hi
  exact ⟨h₁.trans he,h₂.trans he⟩

variable {J : Type} [DecidableEq J] {X : J → Finset Site} {T : Finset J} {e : J}

/-- A rectangle in the original regions with the e-th slot marked. -/
structure Range (D : Finset Site) (A : ℝ) (R r : ℕ) (p : ℤ) (X : J → Finset Site)
    (T : Finset J) (e : J) (t : ℤ) (u : ℝ) : Prop where
  positions : ∀ a, X a ⊆ portion D A R r p T a
  level : ∀ x ∈ X e, x 0 ∈ levels t u R
  lower : 1/R ≤ u
  upper : u ≤ 1

namespace Range

variable (h : Range D A R r p X T e t u)
include h

theorem forward (a : J) : X a ⊆ ahead D A R r p :=
  (h.positions a).trans (portion_forward _)

theorem sub (a : J) : X a ⊆ D := (h.forward a).trans (filter_subset _ _)

theorem positive (hR : 1 ≤ R) : 0 < u := (by positivity : (0:ℝ) < 1/R).trans_le h.lower

theorem nonneg : 0 ≤ u := (by positivity : (0:ℝ) ≤ 1/R).trans h.lower

end Range

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center
end
