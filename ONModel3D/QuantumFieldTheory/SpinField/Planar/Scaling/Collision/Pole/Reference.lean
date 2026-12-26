module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Reference.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Allow

/-! The unit reference point lies beyond a coordinate wall through
the midpoint of one nonzero coordinate. Its normalized response
therefore supplies a source with the same amplitude in every direction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open QFTInfra.Foundation

variable {ν : State} {z : UnitFn} {S : LatticeFamily} {μ : FieldLaw 2}
    {Δ H R ε : ℝ} {y : Point 2} {d : ℕ} {b : ℕ → ℝ}

theorem Unit.admits (hy : Unit Δ y) (hH : 0 < H) (hH' : H ≤ 1/2) (hd : 4 ≤ d) :
    Admits H (1/2) d [] [y] where
  pos := hH
  large := hH'
  lengthX := by simp; omega
  lengthY := hd
  left := by simp
  right := by simpa only [List.forall_mem_singleton, hy.norm] using (by norm_num : (1:ℝ)/2 < 1)
  plain := by simp

theorem Unit.response (hy : Unit Δ y) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hu : UnitCovariance μ Δ) :
    Odd.response ν z Δ (1/2) [0] [] [] [y] = base Δ := by
  rw [response_one h.toRegular hg, List.nil_append, Cloud.joint_pair h hg hu hy.ne_zero.symm,
    hy.kernel, base]

theorem Unit.source (hy : Unit Δ y) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hu : UnitCovariance μ Δ)
    (hc : CollisionLaw μ Δ b) (hH : 0 < H) (hH' : H ≤ 1/2) (hd : 4 ≤ d)
    (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ Source ν z Δ H R ζ ε (1/2) d [] [y] (base Δ) := by
  obtain ⟨w, hx, hw⟩ := hy.wall
  have hs : ∀ x ∈ [] ++ [y], 0 < w.gap x := by simpa using hw
  have hr : |Odd.response ν z Δ (1/2) [0] [] [] [y]| ≤ R := by
    rw [hy.response h hg hu, abs_of_pos (base_pos _)]
    exact (base_le (by linarith only [h.lower] : 0 < Δ)).trans hR
  simpa only [hy.response h hg hu] using (hy.admits hH hH' hd).source h hg hc hx hs hr hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
