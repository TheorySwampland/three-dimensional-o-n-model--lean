module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Face
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common reversal commutes with each transported subtraction, regardless of the source chart. -/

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

open Mixed (strips project chain)
open Mark (Book)

private theorem strips_apply (L : Space ℝ →ₗ[ℝ] ℝ) (D : Module.End ℝ (κ → ℝ))
    (f g : κ → Space ℝ) (x : Space ℝ) :
    strips L D f g x = fill f (D (fun i => L (g i * x))) := by
  rw [strips,Mark.fill_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (· • f i) (Book.apply_entry D _ i).symm

include he hc hd hk hD

theorem project_sign (z w : Atlas.Space) (q : Sphere) (x : Space ℝ) :
    sign ℝ negative (project b L D w z q x) =
      project b L D w z q (sign ℝ negative x) := by
  rw [project,project,map_sub,strips_apply,strips_apply,front s e he hc,
    inverse s e he hc hd hk hD]
  simp only [Function.comp_apply]
  rw [← rear s e he hd hk z w q x]

theorem chain_sign (B : Spacing) (z w : Atlas.Space) (q : Sphere) (x : Space ℝ) (n : ℕ) :
    sign ℝ negative (chain b L D B w z q x n) =
      chain b L D B w z q (sign ℝ negative x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,chain,project_sign s e he hc hd hk hD,ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
