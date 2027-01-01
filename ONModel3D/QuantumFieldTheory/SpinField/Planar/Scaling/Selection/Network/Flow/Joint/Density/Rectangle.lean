module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Machine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ladder

/-! The same stationary substitution preserves both border equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open scoped Classical Matrix

namespace Block

variable {κ ι J : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {u : Wide} {V : Family → ℝ}
    {x : (ι → ℝ) → Table.Map F.Tone} {m : ℕ}
    (S : F.Quantity o (κ × κ)) (T : F.Quantity o (κ × Fin m)) (l : Fin m → κ → ℝ)
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (π : Separated.Quotient D M →ₐ[ℝ] J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

def right (u : Wide) (x : (ι → ℝ) → Table.Map F.Tone) :
    Matrix κ (Fin m) J := Matrix.of fun i j => π (read o u x D M T (i,j))

def lower (J : Type) [CommRing J] [Algebra ℝ J] (l : Fin m → κ → ℝ) :
    Matrix (Fin m) κ J := Matrix.of fun i j => l i j • (1 : J)

include hx h₀ in
set_option maxHeartbeats 1000000 in
theorem rectangle [DecidableEq κ] :
    grid D M π (machine S T l u x) =
      bordered (matrixRead D M π u x S) (right T D M π u x) (lower J l) := by
  ext (i|a) (j|b)
  · have he (z) : entry (.inl i) (.inl j) (machine S T l u x z) =
        (if i = j then 1 else 0) - scalar o u x S (i,j) z := by
      rw [entry_apply,machine,border_upper]
      simp [Pi.single_apply,bounded_finite,scalar]
    simp only [grid,Matrix.of_apply,he,Slot.Grid.sub D M analyticAt_const
      (analytic o u hx h₀ S (i,j)),sample_const,map_sub,map_smul,map_one,
      bordered,Matrix.fromBlocks_apply₁₁,Matrix.sub_apply,Matrix.one_apply,matrixRead,read]
    split <;> simp
  · have he (z) : entry (.inl i) (.inr b) (machine S T l u x z) =
        scalar o u x T (i,b) z := by
      rw [entry_apply,machine,border_upper]
      simp [Pi.single_apply,bounded_finite,scalar]
    simp only [grid,Matrix.of_apply,he]
    rfl
  · have he (z) : entry (.inr a) (.inl j) (machine S T l u x z) = l a j := by
      rw [entry_apply,machine,border_lower]
      simp [Pi.single_apply]
    simp only [grid,Matrix.of_apply,he,sample_const,map_smul,map_one]
    rfl
  · have he (z) : entry (.inr a) (.inr b) (machine S T l u x z) = 0 := by
      rw [entry_apply,machine,border_lower]
      simp
    simp only [grid,Matrix.of_apply,he,sample_const,zero_smul,map_zero]
    rfl

def full (u : Wide) (x : (ι → ℝ) → Table.Map F.Tone)
    (K : F.Quantity o ((κ ⊕ Fin m) × (κ ⊕ Fin m))) :
    Matrix (κ ⊕ Fin m) (κ ⊕ Fin m) J := Matrix.of fun i j => π (read o u x D M K (i,j))

variable [Nonempty κ] [NeZero m] [DecidableEq κ]

include hx h₀ in
theorem read_inverse (hs : S.weight = Weight.one) (ht : T.weight = Weight.one)
    (hV : Steady F.cost F.period_pos o V)
    (hi : IsUnit (border l (bounded (Sum.elim (S.form V) (T.form V))))) :
    full D M π u x (Symbol.bordered S T hs ht hV l hi) *
      bordered (matrixRead D M π u x S) (right T D M π u x) (lower J l) = 1 := by
  rw [← rectangle S T l D M π hx h₀]
  exact inverse D M π (machine_analytic S T l hs ht hx h₀)
    (fun i j => analytic o u hx h₀ (Symbol.bordered S T hs ht hV l hi) (i,j))
    (machine_inverse S T l hs ht hV hi hx h₀)

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
