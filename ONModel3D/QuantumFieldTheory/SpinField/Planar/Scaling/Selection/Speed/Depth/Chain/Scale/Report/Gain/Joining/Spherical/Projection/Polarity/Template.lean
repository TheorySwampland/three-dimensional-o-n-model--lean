module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reversal of a template word is equivalent to moving its basis index. -/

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

theorem right (he : F.ends = b.ends) (hc : b.left = averaged s.system s.orthogonal e c)
    (j : κ) (n : Fin F.ends.count) :
    (-1:ℝ)^(F.ends.inner n).size * F.ends.right j n = ∑ i, entry s e i j * F.ends.right i n := by
  revert n
  rw [he]
  intro n
  suffices h : ∀ v : Ends.Slot b.left b.right,
      (-1:ℝ)^(Ends.inward b.left b.right v).size *
        Ends.takeInner b.left b.right b.base b.unit j v =
      ∑ i, entry s e i j * Ends.takeInner b.left b.right b.base b.unit i v from
    h ((Fintype.equivFin _).symm n)
  rintro (v|v)
  · have h := list s e c j v.val
    dsimp only at h
    rw [← hc] at h
    simp only [Ends.inward,Ends.takeInner,Sum.elim_inl,Pattern.direct,← mul_assoc,h,
      Finset.sum_mul]
  simp [Ends.takeInner]

theorem left (he : F.ends = b.ends) (hd : b.right = averaged s.system s.orthogonal e d)
    (j : κ) (n : Fin F.ends.count) :
    (-1:ℝ)^(F.ends.outer n).size * F.ends.left j n = ∑ i, entry s e i j * F.ends.left i n := by
  revert n
  rw [he]
  intro n
  suffices h : ∀ v : Ends.Slot b.left b.right,
      (-1:ℝ)^(Ends.outward b.left b.right v).size *
        Ends.takeOuter b.left b.right b.base b.unit j v =
      ∑ i, entry s e i j * Ends.takeOuter b.left b.right b.base b.unit i v from
    h ((Fintype.equivFin _).symm n)
  rintro (v|v)
  · simp [Ends.takeOuter]
  have h := list s e d j v.val
  dsimp only at h
  rw [← hd] at h
  simp only [Ends.outward,Ends.takeOuter,Sum.elim_inr,Pattern.inverted,← mul_assoc,h,
    Finset.sum_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
