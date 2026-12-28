module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Line
import Mathlib.Analysis.SpecificLimits.Basic

/-! Reduction of Ir4 (3) to the shrinking-probe conclusion of Ir3, or
its magnetic version in Ir8. The radius and probe multiplier can move
independently on every row. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

/-- Ir3 (2) at fixed backward dyadic ratios for the centered probes
`z i * F_{r i}`, in units of `S i`. -/
structure Shrinks (m : ℝ → ℝ → ℝ) (p : ℝ) (r S z : ℕ → ℝ) : Prop where
  inner : ∀ i, 1 ≤ r i
  support : Tendsto (fun i => r i / S i) atTop (𝓝 0)
  positive : ∀ i, 0 < z i
  walls : ∀ (l : ℕ) (b : ℝ), ((2 : ℝ)^l)^p < b →
    ∀ᶠ i in atTop, z i * m (r i) (((2 : ℝ)^l)⁻¹ * S i) < b

/-- The two readings of the same projected singlet `b ε`. The outer
magnetic word has strictly positive coupling `a`. A zero vector gives
a vanishing wall by the transfer estimate. -/
structure Reads (m C : ℝ → ℝ → ℝ) (r S z : ℕ → ℝ) (e a b : ℝ) : Prop where
  coupling : 0 < a
  here : Tendsto (fun i => z i * C (r i) (S i)) atTop (𝓝 (b*a))
  twice : Tendsto (fun i => z i * C (r i) (2 * S i)) atTop (𝓝 (2^(-e) * (b*a)))
  transfer : b = 0 → Tendsto (fun i => z i * m (r i) (2 * S i)) atTop (𝓝 0)

/-- The physical shrinking-probe input is tested without weights,
history maxima, or any prescribed relation among the radii. -/
def Projection (P : FieldLaw 2) (G d : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (H A : Dipole) (α : ℝ) : Prop :=
  ∀ (r S z : ℕ → ℝ) (Q : FieldLaw 2) (Δ e : ℝ), Limit P G d S Q Δ e →
    Shrinks m (e+α) r S z →
    ∃ (φ : ℕ → ℕ) (a b : ℝ), StrictMono φ ∧
      Reads m (covariance P G H A) (r ∘ φ) (S ∘ φ) (z ∘ φ) e a b

variable {P Q : FieldLaw 2} {G d : ℝ → ℝ} {m C : ℝ → ℝ → ℝ} {H A : Dipole}
  {α e a b : ℝ} {r : ℕ → ℝ} {k : ℕ → ℕ}

theorem Profile.shrinks (h : Profile d (fun i => (2 : ℝ)^(k i) * r i) e)
    (hr : ∀ i, 1 ≤ r i) (hk : Tendsto k atTop atTop)
    (hn : ∀ i, 0 < history α d m (r i) (k i)) :
    Shrinks m (e+α) r (fun i => 2^(k i) * r i)
      (fun i => normalizer α d m (r i) (k i)) := by
  refine ⟨hr, ?_, fun i => div_pos (weight_pos ..) (hn i), h.backward hk hn⟩
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).comp hk)
  refine ht.inv_tendsto_atTop.congr fun i => ?_
  dsimp only [Function.comp_def]
  rw [mul_comm, ← div_div, div_self (zero_lt_one.trans_le (hr i)).ne', one_div]
  rfl

private theorem next_ratio (α : ℝ) (d : ℝ → ℝ) (m C : ℝ → ℝ → ℝ) (r : ℝ) (k : ℕ) :
    weight d r (k+1) * C r (2^(k+1) * r) / history α d m r k =
      2 ^ d (2^k * r) * (normalizer α d m r k * C r (2 * (2^k * r))) := by
  rw [weight, pow_succ', mul_assoc (2 : ℝ) (2^k) r, normalizer, div_mul_eq_mul_div,
    ← mul_div_assoc, mul_assoc]

/-- The doubled outer word contributes exactly the inverse of the
one-step spectral factor in the limit. -/
theorem Reads.cancel (h : Reads m C r (fun i => 2^(k i) * r i)
    (fun i => normalizer α d m (r i) (k i)) e a b)
    (he : Profile d (fun i => (2 : ℝ)^(k i) * r i) e) :
    Tendsto (fun i => (pair d C (r i) (k i + 1) - pair d C (r i) (k i)) /
      history α d m (r i) (k i)) atTop (𝓝 0) ∧
    (Tendsto (fun i => pair d C (r i) (k i) / history α d m (r i) (k i)) atTop (𝓝 0) →
      Tendsto (fun i => wall d m (r i) (k i + 1) /
        history α d m (r i) (k i)) atTop (𝓝 0)) := by
  have hf := tendsto_const_nhds.rpow he.current (.inl (two_ne_zero : (2 : ℝ) ≠ 0))
  have hh := h.here
  simp only [normalizer, div_mul_eq_mul_div] at hh
  constructor
  · have ht := (hf.mul h.twice).sub hh
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul, sub_self] at ht
    simp only [sub_div, pair, next_ratio]
    exact ht
  · intro hz
    have hb : b = 0 := (mul_eq_zero.mp (tendsto_nhds_unique hh hz)).resolve_right h.coupling.ne'
    have ht := hf.mul (h.transfer hb)
    rw [mul_zero] at ht
    simp only [wall, next_ratio]
    exact ht

private theorem Projection.extract (h : Projection P G d m H A α) (hc : Compact P G d)
    (hr : ∀ i, 1 ≤ r i) (hk : Tendsto k atTop atTop)
    (hn : ∀ i, 0 < history α d m (r i) (k i)) :
    ∃ (φ : ℕ → ℕ) (E x y : ℝ), StrictMono φ ∧
      Profile d (fun i => (2 : ℝ)^(k (φ i)) * r (φ i)) E ∧
      Reads m (covariance P G H A) (r ∘ φ) (fun i => 2^(k (φ i)) * r (φ i))
        (fun i => normalizer α d m (r (φ i)) (k (φ i))) E x y := by
  let S (i : ℕ) := (2 : ℝ)^(k i) * r i
  have hs : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun i => le_mul_of_one_le_right (by positivity) (hr i))
      ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).comp hk)
  obtain ⟨ψ, Q, Δ, E, hψ, hl⟩ := hc S hs
  have hw := Profile.shrinks (k := k ∘ ψ) (r := r ∘ ψ) hl.energy (fun i => hr (ψ i))
    (hk.comp hψ.tendsto_atTop) (fun i => hn (ψ i))
  obtain ⟨φ, x, y, hφ, ht⟩ := h _ _ _ _ _ _ hl hw
  exact ⟨ψ ∘ φ, E, x, y, hψ.comp hφ, (hl.subseq hφ.tendsto_atTop).energy, ht⟩

/-- Ir4 (3) from the single-line projection and wall transfer. First
extract a field limit, then take the probe subsequence for that field. -/
theorem Projection.moving (h : Projection P G d m H A α) (hc : Compact P G d) :
    Moving α d m (covariance P G H A) := by
  intro r k hr hk hn
  constructor
  · refine tendsto_of_subseq_tendsto fun v hv => ?_
    obtain ⟨φ, _, _, _, _, he, ht⟩ := h.extract hc (r := r ∘ v) (k := k ∘ v)
      (fun i => hr (v i)) (hk.comp hv) (fun i => hn (v i))
    exact ⟨φ, (ht.cancel he).1⟩
  · intro hz
    refine tendsto_of_subseq_tendsto fun v hv => ?_
    obtain ⟨φ, _, _, _, hφ, he, ht⟩ := h.extract hc (r := r ∘ v) (k := k ∘ v)
      (fun i => hr (v i)) (hk.comp hv) (fun i => hn (v i))
    exact ⟨φ, (ht.cancel he).2 ((hz.comp hv).comp hφ.tendsto_atTop)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
