module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Quadrant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A compact positive magnetic source is an interior value of a strip of wedge orbits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity

open Critical Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space)
open Scalar (Test)
open UniqueCFT.Modular
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {K : StandardSubspace H}
    {c Δ θ r a t : ℝ} {b : Test Q c}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

theorem turn_zero (b : Test Q c) (h₀ : b.Good 0) :
    (b.turn ht h₀).wave = b.wave := by
  refine expVector_congr _ _ (.of_eq (funext fun w => ?_))
  change Level.value c (b.rotated 0) w = _
  rw [b.rotated_value,tiltField_zero]

theorem between (he : AngleReach j K ht)
    (hs : b.Good (-r)) (hθ : b.Good θ) (hv : θ+r ∈ Ioo 0 π) :
    Reach (fun t => unitary K t) (j (b.turn ht hs).wave) (j (b.turn ht hθ).wave) (θ+r) := by
  have ha : b.Good (θ+r + -r) := by rwa [add_neg_cancel_right]
  have hb := b.join ht hs ha
  have hm : ((b.turn ht hs).turn ht hb).wave = (b.turn ht hθ).wave := by
    refine expVector_congr _ _ (.of_eq (funext fun w => ?_))
    change Level.value c ((b.turn ht hs).rotated (θ+r)) w = Level.value c (b.rotated θ) w
    rw [Scalar.Test.rotated_value,b.rotated_value]
    change Level.value c (b.rotated (-r)) _ = _
    rw [b.rotated_value,tiltField_add,show -r+(θ+r) = θ by ring]
  rw [← hm]
  exact (b.turn ht hs).reach ht hb hv he

theorem two_sides (b : Test Q c) : ∃ r > 0, r+r < π ∧ b.Good (-r) ∧ b.Good r := by
  have he : ∀ᶠ r in 𝓝 (0:ℝ), b.Good (-r) := by
    have hm := continuous_neg.tendsto (0:ℝ)
    rw [neg_zero] at hm
    exact hm.eventually b.good
  obtain ⟨r,hr,hm⟩ := Scalar.interval
    ((he.and b.good).and (eventually_lt_nhds (half_pos pi_pos)))
  obtain ⟨⟨⟨h₁,h₂⟩,hs⟩,_⟩ := hm r ⟨hr,le_rfl⟩
  exact ⟨r,hr,by linarith only [hs],h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
