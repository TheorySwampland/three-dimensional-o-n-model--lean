module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Panel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The measured Gram pairing sends the coefficient action to its transpose, hence so does its inverse in the opposite direction. -/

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

open Mark (sign sign_negative word view gram fill column top row Space)

variable {L : Space ℝ →ₗ[ℝ] ℝ} (hk : Mark.Keeps L negative)

include hk in
theorem view_sign (O : Family) (x : Space ℝ) :
    view L O (sign ℝ negative x) = (-1:ℝ)^O.1 * view L O x := by
  change L (word ℝ O * sign ℝ negative x) = (-1:ℝ)^O.1 * L (word ℝ O * x)
  rw [← hk (word ℝ O * sign ℝ negative x),map_mul,sign_negative,smul_mul_assoc,map_smul]
  have hu : sign ℝ negative (sign ℝ negative x) = x := by
    apply Mark.token_ext (U := (sign ℝ negative).comp (sign ℝ negative)) (V := AlgHom.id ℝ _)
    intro z
    simp [Mark.sign_token,negative,Recovery.Letter.Restart.Symmetry.Signed.sign]
  rw [hu,smul_eq_mul]

include he hc in
theorem fill_sign (y : κ → ℝ) :
    sign ℝ negative (fill (column F ℝ) y) = fill (column F ℝ) (V s e y) := by
  simp only [Mark.fill_apply,column,
    map_sum,map_smul,sign_negative]
  exact columns s e he hc (fun n => word ℝ (F.lowWord n)) y

include he hd hk in
theorem top_sign (x : Space ℝ) :
    top F L (sign ℝ negative x) = U s e (top F L x) := by
  funext j
  rw [U_apply]
  change row F L j (sign ℝ negative x) = ∑ i, entry s e i j * row F L i x
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,view_sign hk]
  exact rows s e he hd (fun n => view L (F.topWord n Frame.unit.2) x) j

include he hc hd hk in
theorem inverse {D : Module.End ℝ (κ → ℝ)} (hD : ∀ y, gram F L (D y) = y) (y : κ → ℝ) :
    V s e (D y) = D (U s e y) := by
  have hi := LinearMap.injective_iff_surjective.mpr
    (show Function.Surjective (gram F L) from fun z => ⟨D z,hD z⟩)
  apply hi
  rw [hD,gram,LinearMap.comp_apply,← fill_sign s e he hc,top_sign s e he hd hk]
  exact congrArg (U s e) (hD y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
