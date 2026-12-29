module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap

/-! The first nonzero intersection with a fixed subspace is attained.
A finite upper band gives a constant interval to the right of the
infimum, including its left endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level

open Critical Stress
open Critical.Interaction
open Stress.Insertion.Radial
open Thermal.Dose.Leg (Magnetic Geometry)

variable {K : Kernel 2} {Δ e : ℝ}

theorem first (g : Geometry K Δ) (W : Submodule ℝ (Magnetic K Δ)) (he : 0 ≤ e)
    (hf : FiniteDimensional ℝ (Band (magneticExtension K) Δ e))
    (hn : W ⊓ Band (magneticExtension K) Δ e ≠ ⊥) :
    ∃ d ∈ Set.Icc (0:ℝ) e, W ⊓ Band (magneticExtension K) Δ d ≠ ⊥ ∧
      ∀ b : ℝ, 0 ≤ b → b < d → W ⊓ Band (magneticExtension K) Δ b = ⊥ := by
  let D := {p ∈ Set.Icc (0:ℝ) e | W ⊓ Band (magneticExtension K) Δ p ≠ ⊥}
  have hE : e ∈ D := ⟨⟨he,le_rfl⟩,hn⟩
  have hD : D.Nonempty := ⟨e,hE⟩
  have hl : ∀ p ∈ D, 0 ≤ p := fun _ hp => hp.1.1
  have hb : BddBelow D := ⟨0,hl⟩
  have hd := csInf_le hb hE
  refine ⟨sInf D,⟨le_csInf hD hl,hd⟩,?_,?_⟩
  · rcases hd.eq_or_lt with h|h
    · rwa [h]
    obtain ⟨q,hq,_,heq⟩ := band_gap g.conformal g.bounded h hf
    obtain ⟨p,hp,hpq⟩ := exists_lt_of_csInf_lt hD hq
    rw [← heq]
    exact ne_bot_of_le_ne_bot hp.2 (inf_le_inf_left W (band_mono hpq.le))
  intro b hb₀ hbd
  by_contra h
  exact hbd.not_ge (csInf_le hb (show b ∈ D from ⟨⟨hb₀,hbd.le.trans hd⟩,h⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level
end
