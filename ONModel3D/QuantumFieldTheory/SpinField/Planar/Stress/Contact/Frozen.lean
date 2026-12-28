module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Restoration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Start

/-! After freezing the active leg, include its radial window in the local
observable. The normalized prediction then loses only the magnetic
dimension, with the selected small exponent slack. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n r r' t : ℕ} {b : Spacing} {x : Site}
    {Z : Finset Site} {q : Site → ℝ} {Y : Fin n → Finset Site} {g : Fin n → Site → ℝ}
    {l : Fin n → Fin 2} {R d M P U C L : ℝ} {X H : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

variable {σ ζ F J : ℝ} {t₀ j : ℕ} {bottom : Bool} {i : Fin 2}

theorem radial_observable (hX : IsBoundedObservable X) (ho : StressParity X)
    (hs : DependsOn X (box (firstCube t₀ b j) : Set Site))
    (z : Spacing → Spacing) (bottom : Bool) (i : Fin 2) (c : ℝ) :
    let A := c • (X * radialWindow z b j bottom i)
    IsBoundedObservable A ∧ DependsOn A (box (firstCube t₀ b j) : Set Site) ∧
      StressParity A := by
  refine ⟨(hX.mul (radialWindow_bounded z b j bottom i)).smul c, ?_,
    ho.preserve (radialWindow_parity X z b j bottom i c)⟩
  intro v w he
  have ht := radialWindow_dependsOn (z := z) (bottom := bottom)
    (firstCube_near t₀ b j) i he
  simp only [Pi.smul_apply, Pi.mul_apply, hs he, ht]

theorem Restored.radial (h : Restored ν z n b R σ U P F t₀) (hF : 0 < F)
    (hσ : 0 < σ) (hb : b.val ≤ shellSize j)
    (hX : IsBoundedObservable X) (ho : StressParity X)
    (hs : DependsOn X (box (firstCube t₀ b j) : Set Site))
    (hJ : 0 < J) (hp : prediction (shellSize j ^ (d + ζ) •
      (X * radialWindow z b j bottom i)) (firstCube t₀ b j) ≤ J)
    (hq : CenterBound b Z q P) (hg : PacketData b R U Z Y g) (l : Fin n → Fin 2) :
    |cutPairing ν (X * radialWindow z b j bottom i) z b l Z q Y g (firstCube t₀ b j)| ≤
      F * J * ((t₀ : ℝ) + 5)^σ * shellSize j^(σ - d - ζ) := by
  obtain ⟨hA, hs', ho'⟩ := radial_observable hX ho hs z bottom i (shellSize j ^ (d + ζ))
  have he := h Z q Y g l hq hg _ (firstCube_lower t₀ b j) _ hA hs' ho'
  have hu := shellSize_pos j
  have hv := Real.rpow_pos_of_pos hu (d + ζ)
  rw [cutPairing_smul, abs_mul, abs_of_pos hv] at he
  have hw := Real.rpow_le_rpow (mul_nonneg b.property.le (Nat.cast_nonneg _))
    (firstCube_small t₀ hb) hσ.le
  refine (mul_le_mul_iff_right₀ hv).mp ?_
  refine (he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp hF.le)
    hw (Real.rpow_nonneg (mul_nonneg b.property.le (Nat.cast_nonneg _)) _)
      (mul_pos hF hJ).le)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hu.le,
    mul_left_comm (shellSize j ^ (d + ζ)) (_ * _ * _), ← Real.rpow_add hu,
    show d + ζ + (σ - d - ζ) = σ by ring]
  ring

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
