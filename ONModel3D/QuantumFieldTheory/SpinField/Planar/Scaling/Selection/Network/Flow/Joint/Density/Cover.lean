module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Integral

/-! Before integrating, the pointwise price gate is common to all
insertion directions. Its value is irrelevant on a vanishing row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J P : Type} [CommRing J] [Algebra ℝ J] [MeasurableSpace P]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (E : F.Quantity o (Frame.Place r)) (he : E.weight = F.placed r)
    (m : ℕ) (σ : P → Family) (hσ : Measurable σ) (c : Weight P)

/-- First charge the density to the ambient parameter. -/
def covered : F.Quantity o ((P × Fin r) × Point 2) :=
  F.scale (E.pull (F.spot m σ) (F.measurable_place m hσ))
    ((c.pull Prod.fst measurable_fst).pull Prod.fst measurable_fst) (fun _ => 1) measurable_const

def ChargedAt (F : Frame κ) (m : ℕ) (σ : P → Family) (c : Weight P) (p : P) (y : Point 2) :=
  let w := pad (σ p) (F.around m (σ p) y)
  |(1:ℝ)| * F.diagram.amp w * Real.exp (max 0 (F.diagram.size w - c.size p)) ≤ F.bound * c.amp p

open scoped Classical
include he in
theorem cover_form (p : P) (y : Point 2) (j : Fin r) (W : Family → ℝ) :
    (covered E m σ hσ c).form W ((p,j),y) =
      if ChargedAt F m σ c p y then E.form W (σ p,F.around m (σ p) y,j) else 0 := by

  unfold covered Frame.scale Symbol.rescale
  dsimp only
  change Weight.trim (E.weight.pull (F.spot m σ) (F.measurable_place m hσ))
    ((c.pull Prod.fst measurable_fst).pull Prod.fst measurable_fst)
    (fun _ => 1) F.bound ((p,j),y) * E.form W (σ p,F.around m (σ p) y,j) = _
  rw [he,Weight.trim]
  change (if ChargedAt F m σ c p y then (1:ℝ) else 0) * E.form W (σ p,F.around m (σ p) y,j) = _
  by_cases hc : ChargedAt F m σ c p y
  · rw [ite_eq_left hc,ite_eq_left hc,one_mul]
  rw [ite_eq_right hc,ite_eq_right hc,zero_mul]

open scoped Classical
include he in
theorem cover_read (p : P) (y : Point 2)
    (hp : ChargedAt F m σ c p y ∨ atPlace u x D M π T E (σ p,F.around m (σ p) y) = 0) :
    row (R := Separated.Quotient D M) π T
      (fun j => read o u x D M (covered E m σ hσ c) ((p,j),y)) =
      atPlace u x D M π T E (σ p,F.around m (σ p) y) := by

  by_cases hc : ChargedAt F m σ c p y
  · unfold atPlace
    refine congrArg (row (R := Separated.Quotient D M) π T)
      (funext fun j => congrArg (sample D M) (funext fun z => ?_))
    rw [scalar,cover_form E he,ite_eq_left hc]
    rfl
  have hz (j) : read o u x D M (covered E m σ hσ c) ((p,j),y) = 0 := by
    have h : scalar o u x (covered E m σ hσ c) ((p,j),y) = fun _ => 0 := by
      funext z
      rw [scalar,cover_form E he,ite_eq_right hc]
    rw [read,h,sample_const,zero_smul]
  rw [hp.resolve_left hc]
  simp only [row,hz,map_zero,zero_mul,Finset.sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
