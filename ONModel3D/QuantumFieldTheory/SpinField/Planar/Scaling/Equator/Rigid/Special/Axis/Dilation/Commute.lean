module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Antiunitary
import Mathlib.Tactic.Linarith

/-! The dilation of a physical vacuum commutes with every vacuum symmetry
that preserves the future cone, and with every antiunitary time reversal.
A time reversal exchanges the two light cones, and their modular groups are
inverse to each other. It is enough to know the reversal on plane regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Modular.Inclusion (Ground StandardAt)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E}

/-- Symmetries of the future cone commute with the dilation. -/
theorem dilation_commute (h : StandardAt (G.net.alg forward) G.vacuum) {Z : Motion E}
    (hz : Z G.vacuum = G.vacuum) (hi : conjugate Z (G.net.alg forward) = G.net.alg forward)
    (r : ℝ) (x : E) : Z (dilation h r x) = dilation h r (Z x) := by
  have hc := unitary_covariant h.1 h.2 hi hz h.1 h.2 r
  have hx := DFunLike.congr_fun hc (Z x)
  change dilation h r (Z x) = Z (dilation h r (Z.symm (Z x))) at hx
  rw [hx, Z.symm_apply_apply]

/-- Reversal of time. -/
def past (p : Point) : Point := (p.2.2, p.2.1, p.1)

theorem past_forward : past '' forward = backward := by
  have ht (p : Point) : time (past p) = -time p := by simp [time, past]; ring
  have hx (p : Point) : position (past p) = position p := by
    apply Complex.ext
    · simp [position, past]
    · simp [position, past, add_comm]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change ‖position (past q)‖ < -time (past q)
    rw [hx, ht, neg_neg]
    exact hq
  · intro hp
    refine ⟨past p, ?_, rfl⟩
    change ‖position (past p)‖ < time (past p)
    rw [hx, ht]
    exact hp

/-- An antiunitary time reversal of the net commutes with the dilation. -/
theorem Speed.reversal (h : Speed G T) (S : Space G T R) (J : Conjugation E)
    (hj : J.act G.vacuum = G.vacuum)
    (hi : J.image (G.net.alg Dilation.forward) = G.net.alg (Dilation.past '' Dilation.forward)) (r : ℝ) (x : E) :
    J.act (dilation h.future r x) = dilation h.future r (J.act x) := by
  rw [past_forward] at hi
  have hs (x : E) : x ∈ (standard h.future.1 h.future.2).toClosedSubmodule ↔
      J.act x ∈ (standard h.past.1 h.past.2).toClosedSubmodule := by
    have h' := Thermal.Dose.Transport.Physical.space_iff J hj (G.net.alg Dilation.forward) x
    rwa [hi] at h'
  exact (Thermal.Dose.Transport.Physical.motion_image J hs r x).trans (h.opposite S r (J.act x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
