module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Edit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Project
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The entire finite mixed program intertwines the algebra reversal with reversal of the input legs. -/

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

open Speed.Depth.Radial.Magnetic.Word
open Mark (token)
open Mark.Source (value)
open Mixed (labels)

include he hc hd hk hD

theorem program (B : Spacing) {σ : Diagram.Shape} (x p : Diagram.Data σ)
    (z : Diagram.Chain σ → Atlas.Space) (w : Atlas.Space) (A R : ℝ) :
    sign ℝ negative (value L (token ℝ ∘ labels b B x p z w) (Mark.Book.key D)
      ((b.scheme σ).program A R p)) =
    value L (edit b B x p z w) (Mark.Book.key D) ((b.scheme σ).program A R p) := by
  let l := token ℝ ∘ labels b B x p z w
  let r := edit b B x p z w
  let k := Mark.Book.key (s := σ) D
  have h (n : ℕ) (i : Diagram.Branch σ) :
      sign ℝ negative (value L l k ((b.scheme σ).build A R p n i)) =
        value L r k ((b.scheme σ).build A R p n i) := by
    induction n generalizing i with
    | zero =>
      rw [Cut.Scheme.build,Mark.Source.word,Mark.Source.word,Multiset.map_zero,
        Multiset.map_zero,Multiset.prod_zero,map_one]
    | succ n ih =>
      rw [Cut.Scheme.build]
      cases i with
      | inl i =>
        rw [Cut.Scheme.step,Mark.Source.word,Mark.Source.word,Multiset.map_singleton,
          Multiset.map_singleton,Multiset.prod_singleton,Multiset.prod_singleton]
        rfl
      | inr i =>
        unfold l r k
        rw [Cut.Scheme.step,Mixed.wall,wall,chain_sign s e he hc hd hk hD,Mark.Source.merge,
          Mark.Source.merge,map_prod]
        exact congrArg (fun y => Mixed.chain b L D B w (z i) (x.2 i) y _) <|
          Finset.prod_congr rfl fun j _ => ih j
  rw [Cut.Scheme.program,Mark.Source.merge,Mark.Source.merge,map_prod,Cut.Scheme.branch]
  exact Finset.prod_congr rfl fun j _ => h _ j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
