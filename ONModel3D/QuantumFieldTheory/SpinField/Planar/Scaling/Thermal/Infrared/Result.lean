module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Recovery

/-! The infrared iteration on a heated XY realization. Every wall is
sampled at its own rounded radius on the original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Collision Filter Infrared

variable {ν : State} {S : LatticeFamily} {p : RealTest}
  {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {G d : ℝ → ℝ} {H A : Dipole} {α D : ℝ}

/-- The same row as in the heated realization, including the multiplier
from the critical probe and the actual inverse temperature. -/
def HeatedLimit.lattice (h : HeatedLimit ν S p T q u Q P) (hS : IsRawField S) (i : ℕ) : Row :=
  ⟨temperature NonGaussian.betaChi T (u i) q, u i, h.pos i, S, hS, probeUnit ν S p⟩

/-- Ir4 (2), at loss `1/16`, from single-cluster spectral data,
magnetic recovery and the original lattice estimates. No chain
inequality or covariance lower bound is an input. -/
theorem HeatedLimit.infrared (h : HeatedLimit ν S p T q u Q P)
    (hS : IsRawField S) (hT : Tendsto T atTop atTop) (hq : 0 < q)
    (hH : H.Admissible) (hi : H.Inside) (hA : A.Admissible) (ho : A.Outside)
    (hG : ∀ s, 0 < s → 0 < G s)
    (hα : 0 < α) (hd : ∀ s, 1 ≤ s → d s ≤ 11/4)
    (hc : Compact P G d) (hr : Coupled P G d H A α)
    (hD : 1 ≤ D) (hm : Initial (h.lattice hS) G H D)
    (hw : ∀ s : ℝ, 1 ≤ s → ∀ᶠ i in atTop, (h.lattice hS i).Separated G A s D)
    (ht : Transfer P G d (wallCost (h.lattice hS) G H) α)
    (hp : Recovery (h.lattice hS) P G d H A α) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ r : ℝ in atTop, ∃ c > (0 : ℝ), ∀ j : ℕ,
      c * ((2 : ℝ)^j * (2^k * r))^(-(45:ℝ)/16) ≤
        Infrared.covariance P G H A r (2^j * (2^k * r)) := by
  have hl : HasFieldLimit atTop (fun i => (h.lattice hS i).field) P := h.heated
  have hproj := hp.projection hα hm hl ht
  exact (h.line hS hT hq hH hA hG hα hd hc hproj ht hr hD hm.wall_bound
    (fun _ hr _ hs => hm.compare hl hi ho hD h.strict.tendsto_atTop hw hr hs)).lower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
