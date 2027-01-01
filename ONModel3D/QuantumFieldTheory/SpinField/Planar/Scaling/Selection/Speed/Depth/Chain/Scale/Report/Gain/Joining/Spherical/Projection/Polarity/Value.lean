module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar reading of a mixed graph is invariant under reversal of its original legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Critical
open Eliminate (Label low averaged bandTurn)
open Mark (negative)
open scoped Classical RealInnerProductSpace

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ p₀ : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))

variable {F : Frame κ} {b : Mark.Book κ}
    {c : κ → Label b.lo b.hi →₀ ℝ} {d : κ → Mobius.Table.Outside →₀ ℝ}
    (he : F.ends = b.ends) (hc : b.left = averaged s.system s.orthogonal e c)
    (hd : b.right = averaged s.system s.orthogonal e d)

open Mark (Space fill sign word)
open Mixed (lift)
variable {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}
    (hk : Mark.Keeps L negative) (hD : ∀ y, Mark.gram F L (D y) = y)

open Mark.Orbit (polarity)
open Mixed (Graph)
open Network.Flow.Mark

include he hc hd hk hD

theorem value (hf : Fit F) (g : Graph) (w : Atlas.Space)
    (hw : Legal F.protect F.ratio.val (g.place w).2) :
    polarity negative g.word * g.value w b L D F = g.value w b L D F := by
  have hm := program s e he hc hd hk hD F.ratio (g.initial w) (Tree.data (g.place w))
    (g.patch w) w F.protect F.ratio.val
  have ht : sign ℝ negative (g.state w b L D F) =
      polarity negative g.word • g.state w b L D F := hm.trans (scalar b L D w g hf hw)
  have hu := hk (g.state w b L D F)
  rw [ht,map_smul,smul_eq_mul] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
