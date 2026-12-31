module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Pulse

/-! Each normalized input has a constant residue after projection. The projected values at time zero span all coordinates in the coefficient algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix Module
open Network.Flow.Mark (Chain)
open scoped Classical

variable {ι κ τ J X : Type} [CommRing J] [Algebra ℝ J] [Fintype κ] [Fintype ι]
    [Fintype τ] [DecidableEq τ] [AddCommGroup X] [Module J X] [FiniteDimensional ℝ J]
    {a : Chain κ J X} {S : Matrix κ ι J} {P : Matrix ι κ J}
    {Q : Matrix τ ι J} {U : Matrix ι τ J} {A T : Matrix τ τ J} {ρ : J →ₐ[ℝ] ℝ}
    {p : ℕ} {z : ι → ℕ → ι → J}
    (g : Regular ρ p Q (step a (row a P) S) U A T)
    (h : ∀ j, Capture a S P p (trigger a S j) (z j))

include g h in
theorem pulse_modes (i : τ) (j : ι) : Modes p {1}ᶜ
    (fun n => ρ ((Q * pulses a S P n) i j) - ρ ((Q *ᵥ z j 0) i)) := by
  let y := direct a (row a P) (a.F (trigger a S j))
  have he (n : ℕ) : ρ ((Q *ᵥ z j n) i) = ρ ((Q *ᵥ z j 0) i) := by
    have hf := g.fixed (direct_solves a (row a P) S P (trigger a S j) (h j).symmetry)
      (h j).critical
    rw [congrFun hf n]
    exact congrFun (g.constant (Q *ᵥ z j 0) n) i
  have hx (n : ℕ) : ρ ((Q * pulses a S P n) i j) - ρ ((Q *ᵥ z j 0) i) =
      ∑ k, ρ (Q i k * (y - z j) n k) := by
    rw [← he n,← map_sub,← map_sum]
    change ρ ((Q *ᵥ y n) i - (Q *ᵥ z j n) i) = _
    rw [← Pi.sub_apply,← Matrix.mulVec_sub]
    rfl
  simp only [hx]
  exact modes_sum univ _ fun k _ =>
    (h j).critical.rest k (ρ.toLinearMap.comp (LinearMap.mulLeft ℝ (Q i k)))

include g h in
theorem pulse_surjective (hs : ∀ y, P *ᵥ S *ᵥ y = y) (he : Enclosed a S P) :
    Function.Surjective ((Matrix.of (fun i j => ρ ((Q *ᵥ z j 0) i))).mulVec) :=
  (impulse a S P hs he).reaches g (pulse_modes g h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
