module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Template

/-! New shells carry no internal sign. Negating a column
therefore changes the sign of the original magnetic template
alone, even after arbitrarily many shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Unroll

open Network Network.Flow
open Critical (Spacing)
open Mixed (Graph)
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Letter.Period.Magnetic (N)

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Atlas.Space}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "δ" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

open Mark (negative)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Signed)

variable (z : Anchor v) (α : Spacing)

theorem sign_grow (r : ℕ) (g : Graph) :
    polarity negative (Arm.grow v z α r g).word = polarity negative g.word := by
  cases r with
  | zero => rfl
  | succ r =>
    rw [polarity,polarity]
    change (∏ i : Fin (g.word.1+1),
      if (Arm.prepend (Arm.shell z.center α r) g.word.2 i).marks = 0 then
        negative.sign (Arm.prepend (Arm.shell z.center α r) g.word.2 i).pin.2.2 else 1) = _
    rw [Fin.prod_univ_succ]
    have hh : (Arm.shell z.center α r).marks ≠ 0 := Nat.succ_ne_zero r
    simp only [Arm.cons_zero,Arm.cons_succ,hh,ite_false,one_mul]

theorem sign_image (t : Spacing) (w : Flow.Pattern) :
    polarity negative (Patch.image z α t w).word = (-1:ℝ)^w.size := by
  rw [polarity]
  change (∏ i : Fin w.size, if ((w.at t (z.center,α)).2 i).marks = 0 then
    negative.sign ((w.at t (z.center,α)).2 i).pin.2.2 else 1) = _
  have h₀ (i : Fin w.size) : ((w.at t (z.center,α)).2 i).marks = 0 := rfl
  simp only [negative,Signed.sign,ite_true,h₀,prod_const,card_univ,Fintype.card_fin]

theorem image_neg (M : Model F) (t ρ : Spacing) (w : Flow.Pattern) (l : ℝ) (j : ℕ) :
    Polarity.neg (M.raw l (Arm.grow v z α j (Patch.image z ρ t w))) =
      (-1:ℝ)^w.size • M.raw l (Arm.grow v z α j (Patch.image z ρ t w)) := by
  rw [Polarity.neg_raw,sign_grow,sign_image]

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
