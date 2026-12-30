module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Branch.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Unitary
import UniqueCFT.Entropy.WordUnitary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare charges using only the local state norm. For a measurement
at the far end the larger algebra includes the whole commutant. It
is preserved under the same unitary that aligns the two vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (conjugate)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P Q X : VonNeumannAlgebra H} {Ω x y : H} {A B t : ℝ}
    {U : unitary (H →L[ℂ] H)}

theorem Available.move (hy : Available M Ω y A) (hU : U.val ∈ M.commutant) :
    Available M Ω (U.val y) A := by
  refine ⟨hy.one,fun s hs => ?_⟩
  obtain ⟨Y,hY⟩ := hy.at_scale s hs
  refine ⟨U.val * Y,mul_mem hU hY.remote,?_,?_⟩
  · rw [CStarRing.norm_coe_unitary_mul]
    exact hY.norm
  · rw [mul_apply_eq_comp,← map_sub,Unitary.norm_map U]
    exact hY.error

theorem charge_move (hP : P ≤ M) (hQ : Q ≤ M ∨ M.commutant ≤ Q) (hX : X ≤ M)
    (hy : ‖y‖ = 1) (hU : U.val ∈ M.commutant) :
    chargeAt (U.val y) P Q X = chargeAt y P Q X := by
  have he : conjugate (motion U) Q = Q :=
    hQ.elim (fun h => conjugate_partner hU (anti h)) (fun h => conjugate_internal (h hU))
  have h := chargeAt_conjugate (motion U) hy P Q X
  rwa [motion_apply,conjugate_partner hU (anti hP),he,conjugate_partner hU (anti hX)] at h

/-- The estimates are uniform for a common cost of preparation. -/
theorem Branch.compare_local [Nontrivial H] (h : Branch M Ω P Q X B)
    (hP : P ≤ M) (hQ : Q ≤ M ∨ M.commutant ≤ Q) (hX : X ≤ M)
    (hx : Available M Ω x A) (hy : Available M Ω y A) (ht : 0 < t) (hu : t ≤ 1)
    (hn : ‖x‖ = 1) (hm : ‖y‖ = 1) (hd : Align.Close M x y (t^16/8)) :
    |(chargeAt x P Q X).toReal - (chargeAt y P Q X).toReal| ≤ 26000*(B*A^3)*t := by
  obtain ⟨U,hU,he⟩ := exists_unitary hn hm (by positivity : 0 < t^16/8) hd
  have hs : ‖x-U.val y‖ ≤ t^8 := by
    apply le_of_sq_le_sq _ (by positivity)
    exact he.trans_eq (by ring)
  rw [← charge_move hP hQ hX hm hU]
  exact h.compare hx (hy.move hU) ht hu hn ((Unitary.norm_map U y).trans hm) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
