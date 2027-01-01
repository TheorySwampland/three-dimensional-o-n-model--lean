module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Entry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Changing the chart of a face preserves every leg color and the two endpoint actions. -/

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

theorem placed (z w : Atlas.Space) (x : Family) :
    sign ℝ negative (lift ℝ z w (word ℝ x)) =
      (-1:ℝ)^x.1 • lift ℝ z w (word ℝ x) := by
  rw [Mixed.lift_word,Mark.sign_negative]
  rfl

include he hc in
theorem front (z w : Atlas.Space) (q : Sphere) (v : κ → ℝ) :
    sign ℝ negative (fill (lift ℝ z w ∘ b.front ℝ q) v) =
      fill (lift ℝ z w ∘ b.front ℝ q) (V s e v) := by
  have heq (i : κ) : b.front ℝ q i = ∑ n, F.ends.right i n •
      word ℝ ((F.ends.inner n).at F.ends.unit q) := by rw [he,b.front_eq]; rfl
  simp only [Mark.fill_apply,Function.comp_apply,heq,map_sum,map_smul,placed]
  exact columns s e he hc (fun n => lift ℝ z w (word ℝ ((F.ends.inner n).at F.ends.unit q))) v

include he hd hk in
theorem rear (z w : Atlas.Space) (q : Sphere) (x : Space ℝ) :
    (fun i => L (lift ℝ z w (b.rear ℝ q i) * sign ℝ negative x)) =
      U s e (fun i => L (lift ℝ z w (b.rear ℝ q i) * x)) := by
  have heq (i : κ) : b.rear ℝ q i = ∑ n, F.ends.left i n •
      word ℝ ((F.ends.outer n).at F.ends.unit q) := by rw [he,b.rear_eq]; rfl
  funext j
  rw [U_apply]
  simp only [heq,map_sum,map_smul,Mixed.lift_word,Finset.sum_mul,smul_mul_assoc,smul_eq_mul]
  have hh (a : Family) : L (word ℝ a * sign ℝ negative x) = (-1:ℝ)^a.1 * L (word ℝ a * x) :=
    view_sign hk a x
  simp only [hh]
  exact rows s e he hd (fun n =>
    L (word ℝ (Mixed.place z w ((F.ends.outer n).at F.ends.unit q)) * x)) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
