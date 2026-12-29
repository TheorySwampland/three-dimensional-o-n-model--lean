module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch

/-! A bounded product test on the actual digit matrices is controlled
by the physical pair, for the one chosen ultrafilter of lattice rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Matrix.Norms.L2Operator

variable {U : Ultrafilter Index} {D : Ultra.Flow Wave.Layer}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}

theorem Products.patch (P Q : Patch)
    (h : ∀ᶠ p : Index in U, P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Plane.layer p.2.1)
    (V : H →ₗᵢ[ℂ] D.regular U) (hv : Ultra.vector U Wave.state = (V Ω).val)
    (ht : ∀ (L : ℝ), 0 ≤ L →
      ∀ (X : ∀ i, Matrix (P.space i) (P.space i) ℂ)
        (Y : ∀ i, Matrix ((P.remove Q).space i) ((P.remove Q).space i) ℂ)
        (hx : ∀ i, ‖X i‖ ≤ L) (hy : ∀ i, ‖Y i‖ ≤ L),
        let c := Wave.coords P Q h
        let S := c.lift (Wave.westSeq (P.remove Q).space (P.extra Q) X hx)
        let T := c.lift (Wave.eastSeq P.space (P.extra Q) Y hy)
        Recover.pullback V (D.compress U S) ∈ A ∧
          ∃ b ∈ B, (∀ x, D.compress U T (V x) = V (b x)) ∧ D.Local U S T) :
    Products U (P.joint Q) (resolvent Ω A B) := by
  have hΩ : ‖Ω‖ = 1 := by
    rw [← V.norm_map]
    change ‖(V Ω).val‖ = 1
    rw [← hv, Wave.norm_state]
  refine Products.of_record (E := fun _ => Ultra.Space U
    (Wave.Family P.space (P.remove Q).space (P.extra Q))) hΩ ?_
  intro U' hu n L hL X Y hX hY
  obtain rfl := Ultrafilter.eq_of_le hu
  have hx i j := (Wave.norm_complex_le (X i j)).trans (hX i j)
  have hy i j := (Wave.norm_complex_le (Y i j)).trans (hY i j)
  exact of_chart (P.joint_eq_array Q) (P.array_trace Q) (Wave.coords P Q h) V
    ((Wave.coords_vacuum P Q h).trans hv) X Y hx hy fun j =>
      ht L hL _ _ (fun i => hx i j) (fun i => hy i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
