module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Energy.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Energy.Decay
import Mathlib.Tactic.Positivity

/-! The cubic potential has a uniformly bounded rescaled inward
reading on the sphere of every finite prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical Reference Meet.Reading

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
variable {r : ℕ} (s : Setup v r) (u : Fin r → ℝ)

open NonGaussian (betaChi)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem energy (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v) :
    ∃ C ≥ (0:ℝ), ∀ (N : ℕ) (f : (↥(box N) → A) → ℝ),
      (∑ n ∈ Finset.range (N+1), (piece (s.potential u) n).val) =
        (Hilbert.tests v.q).expand (box N) f →
      ‖(v.cylinder f).read v.system‖ ≤ C / ((N:ℝ)+1)^3 := by
  obtain ⟨L,hL,hl⟩ := s.low_bound u hν hS hp hQ he
  obtain ⟨H,hH,hh⟩ := high_bound (v := v) (s.potential u)
  refine ⟨H+L,add_nonneg hH hL,?_⟩
  intro N f hf
  let X := (v.cylinder f).read v.system
  let := v.system.finite 3
  let Y := (band Q Δ).starProjection X
  have ht : ‖X‖ ≤ ‖X-Y‖ + ‖Y‖ := by simpa only [sub_add_cancel] using norm_add_le (X-Y) Y
  rw [le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (hh N f hf) (hl N f hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end
