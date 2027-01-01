module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Template
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transpose the sign on finite sums of labelled columns and rows. -/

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

include he hc in
theorem columns {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (x : Fin F.ends.count → Y) (v : κ → ℝ) :
    (∑ j, v j • ∑ n, F.ends.right j n • (((-1:ℝ)^(F.ends.inner n).size) • x n)) =
      ∑ i, V s e v i • ∑ n, F.ends.right i n • x n := by
  have h (j : κ) : (∑ n, F.ends.right j n • (((-1:ℝ)^(F.ends.inner n).size) • x n)) =
      ∑ i, entry s e i j • ∑ n, F.ends.right i n • x n := by
    simp only [Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_smul,mul_comm,right s e he hc,Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  simp only [h,V_apply,Finset.sum_smul]
  conv_lhs => enter [2,j]; rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_smul,smul_comm]

include he hd in
theorem rows (x : Fin F.ends.count → ℝ) (j : κ) :
    (∑ n, F.ends.left j n * ((-1:ℝ)^(F.ends.outer n).size * x n)) =
      ∑ i, entry s e i j * ∑ n, F.ends.left i n * x n := by
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_assoc,mul_comm _ ((-1:ℝ)^_),left s e he hd,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
