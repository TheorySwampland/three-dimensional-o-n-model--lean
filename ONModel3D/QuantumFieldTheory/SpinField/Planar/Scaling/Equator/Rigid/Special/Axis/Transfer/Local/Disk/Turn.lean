module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Source
public import UniqueCFT.Geometry.Sector.Wing
public import UniqueCFT.Geometry.Wedge.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Rotation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Opposite
import UniqueCFT.Conformal.Modular.Table.Translation

/-! The opening chart is a half-turn followed by time translation,
both acting on the same physical net and vacuum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector
open UniqueCFT.Modular.Inclusion
open Loop.Time

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {t : ℕ → ℝ} {V : Filter Light.Index} {T : Translation H}

theorem opening_turn (q : Lower.Source G t V) (hT : T.Covariant G.net.alg)
    (hΩ : ∀ d, T.op d G.vacuum = G.vacuum) (r : ℝ) :
    ∃ u : Motion H, u G.vacuum = G.vacuum ∧
      ∀ O, IsOpen O → conjugate u (G.net.alg O) = G.net.alg (Wing.turn r '' O) := by
  obtain ⟨U, hU, hR⟩ := Margin.rotations q.motion q.reflect
  let a : Point := (-r, 0, r)
  let A := UniqueCFT.Modular.Table.translation T a
  refine ⟨A * U Real.pi, ?_, fun O ho => ?_⟩
  · change T.op a (U Real.pi G.vacuum) = G.vacuum
    rw [hU, hΩ]
  · rw [conjugate_mul, hR _ O ho, UniqueCFT.Modular.Table.translate_eq hT,
      Set.image_image, Turn.rotate_pi]
    have he (p : Point) : halfTurn p + a = Wing.turn r p := by
      ext <;> simp [a, halfTurn, Wing.turn, sub_eq_add_neg, add_comm]
    simp_rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
