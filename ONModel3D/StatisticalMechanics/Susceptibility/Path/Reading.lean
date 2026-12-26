module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Expansion
public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Arm
public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Budget

/-! The spin readings for the path segments left after cutting one or two
copies of edges. Finiteness is part of each identity, to permit signed
linear combinations of the resulting observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open Weight LeeYang
open Stiffness.Spectator (unit)
open LayerBridge.Capacity (mean_sub)

structure Valued (a : ℝ≥0∞) (r : ℝ) : Prop where
  finite : a ≠ ∞
  value : a.toReal = r

namespace Valued

variable {a b : ℝ≥0∞} {r s : ℝ}

theorem ofReal (hr : 0 ≤ r) : Valued (ENNReal.ofReal r) r :=
  ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr⟩

theorem zero : Valued 0 0 := ⟨by simp, by simp⟩

theorem one : Valued 1 1 := ⟨by simp, by simp⟩

theorem half : Valued (2⁻¹ : ℝ≥0∞) (2⁻¹ : ℝ) := ⟨by simp, by simp⟩

theorem add (h : Valued a r) (k : Valued b s) : Valued (a + b) (r + s) :=
  ⟨ENNReal.add_ne_top.mpr ⟨h.finite, k.finite⟩, by
    rw [ENNReal.toReal_add h.finite k.finite, h.value, k.value]⟩

theorem mul (h : Valued a r) (k : Valued b s) : Valued (a * b) (r * s) :=
  ⟨ENNReal.mul_ne_top h.finite k.finite, by rw [ENNReal.toReal_mul, h.value, k.value]⟩

theorem cancel (h : Valued (a + b) r) (k : Valued a s) : Valued b (r - s) := by
  have hb := (ENNReal.add_ne_top.mp h.finite).2
  refine ⟨hb, ?_⟩
  rw [← h.value, ← k.value, ENNReal.toReal_add k.finite hb, add_sub_cancel_left]

theorem hasSum {ι : Type} {g : ι → ℝ≥0∞} (h : Valued (∑' i, g i) r) :
    HasSum (fun i => (g i).toReal) r := by
  rw [← h.value, ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top h.finite)]
  exact ENNReal.hasSum_toReal h.finite

end Valued

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

theorem read_arm (hf : 0 ≤ f) (x : V) :
    Valued ((arm A f x).read (vacuum A f)) (A.m f x) := by
  rw [read_vacuum, ← one_arm]
  refine ⟨paired_finite A hf _, ?_⟩
  rw [paired_value A hf, Frame.m]
  exact congrArg _ (funext fun σ => monomial_unit A (0,x) σ)

theorem read_difference (hf : 0 ≤ f) (p q : Degree V) (P : Weight (V → ℕ))
    (h : paired A f p = paired A f q + P * paired A f 0) :
    Valued (P.read (vacuum A f)) (mean (A.action f) fun σ =>
      monomial A p σ - monomial A q σ) := by
  have hp : Valued ((paired A f p).read (normalizedRadial A f))
      (mean (A.action f) (monomial A p)) :=
    ⟨paired_finite A hf _, paired_value A hf _⟩
  have hq : Valued ((paired A f q).read (normalizedRadial A f))
      (mean (A.action f) (monomial A q)) :=
    ⟨paired_finite A hf _, paired_value A hf _⟩
  rw [h, add_read, ← read_vacuum] at hp
  rw [mean_sub _ (continuous_monomial A p) (continuous_monomial A q) (Probe.continuous_action A f)]
  exact hp.cancel hq

theorem read_pair (hf : 0 ≤ f) (a b : V) :
    Valued ((arm A f a * arm A f b).read (vacuum A f)) (pair A f a b) := by
  have h := read_difference A hf _ _ _ (paired_difference A f a b)
  simpa [monomial_add, monomial_unit, color, pair] using h

theorem read_tag (hf : 0 ≤ f) (a b x y : V) :
    Valued ((arm A f a * arm A f b * segment A x y).read (vacuum A f)) (tag A f a b x y) := by
  have h := read_difference A hf _ _ _ (paired_mixed A f a b x y)
  simpa [monomial_add, monomial_unit, color, tag, sub_mul, mul_assoc] using h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
