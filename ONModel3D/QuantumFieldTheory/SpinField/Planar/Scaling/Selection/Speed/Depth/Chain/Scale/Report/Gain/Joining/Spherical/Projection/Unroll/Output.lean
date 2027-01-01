module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Turn
import Mathlib.Tactic.Ring

/-! The physical output transforms by the front matrix of the
same book, independently of the actual magnetic exponent. -/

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

open Network.Eliminate (low Label averaged)

variable [Fintype κ] {Q : FieldLaw 2} {Δ p₀ : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {book : Mark.Book κ} {c : κ → Label book.lo book.hi →₀ ℝ}
    (he : F.ends = book.ends) (hc : book.left = averaged s.system s.orthogonal e c)

include he hc in
theorem columns {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Fin F.ends.count → E) (J : E →L[ℝ] E)
    (hP : ∀ k, J (P k) = (-1:ℝ)^(F.ends.inner k).size • P k) (y : κ → ℝ) :
    J (∑ i, y i • ∑ k, F.ends.right i k • P k) =
      ∑ i, Polarity.V s e y i • ∑ k, F.ends.right i k • P k := by
  simp only [map_sum,map_smul,hP,Polarity.V_apply]
  simp only [Finset.sum_smul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_smul,smul_comm (Polarity.entry s e _ i) (y i),← Finset.smul_sum]
  refine congrArg (y i • ·) ?_
  simp only [Finset.smul_sum]
  rw [sum_comm (s := univ (α := κ))]
  refine sum_congr rfl fun k _ => ?_
  simp only [smul_smul,← Finset.sum_smul,← Polarity.right s e he hc i k]
  rw [mul_comm]

include he hc in
theorem emit_sign (x : Cell (n*b)) (d : ℝ) (j : ℕ) (y : κ → ℝ) :
    Polarity.neg (h.emit x d j y) = h.emit x d j (Polarity.V s e y) := by
  rw [Patch.Link.emit,Patch.write_value,Patch.write_value]
  refine columns s e he hc _ _ (fun k => ?_) y
  rw [map_smul,map_smul,image_neg,smul_comm ((-1:ℝ)^_),smul_comm ((-1:ℝ)^_)]

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
