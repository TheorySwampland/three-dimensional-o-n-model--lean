module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Hole

/-! At the origin the translated hole is the numerator of the measured lag column, including its exact vacuum subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Reference Finset PowerSeries WordJet
open Meet.Reading (project)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)

theorem center (h : TreeJet.Consistent U s (-(j:ℤ)))
    (v : X → X → (↥(box (j^2)) → A) → Direction)
    (x y : X) (m : Fin 2 → A → ℝ) (w : List Signal.Mark) :
    hole U s j v x y 0 (Lag.product j w m) * Lag.normalize m U s j w x =
      Lag.insertMarked m U s j w v x y := by
  have hi : region j 0 (Lag.sites j w) ⊆ Lag.sites j w := by
    refine union_subset ?_ (Subset.refl _)
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    change 0+b ∈ Lag.sites j w
    rw [zero_add]
    exact Lag.central j w hb
  rw [larger U s j h v x y 0 _ hi,Lag.insertMarked]
  have he : translated (S := Lag.sites j w) 0 (v x y) ∘ project hi = v x y ∘ Lag.core j w := by
    funext a
    refine congrArg (v x y) ?_
    funext b
    refine congrArg a (Subtype.ext ?_)
    exact zero_add b.val
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end
