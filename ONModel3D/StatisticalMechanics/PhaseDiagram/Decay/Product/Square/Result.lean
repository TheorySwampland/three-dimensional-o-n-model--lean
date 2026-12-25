module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Positive
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Line
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Plane

/-! Positivity of the entrywise product of the ordinary two-point matrix and
the matrix of the second charge at a fixed site, for a finite graph with two,
three or four components, non-gaussianity/reconnect/product.md, equation (1).
Self loops and repeated edges are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open LayerBridge.Capacity (exchange)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N}

theorem card_residual (h : i ≠ j) : Fintype.card (Residual i j) + 2 = N := by
  have hs := sum_residual h fun _ => 1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  rw [one_add_one_eq_two] at hs
  exact_mod_cast hs.symm

/-- The transverse space of four components as the complex plane. -/
theorem exists_plane (h : i ≠ j) (hN : (N : ℕ) = 4) : Nonempty (Transverse i j ≃ₗᵢ[ℝ] ℂ) := by
  have hc : Fintype.card (Residual i j) = Fintype.card (Fin (2 : ℕ+)) := by
    have := card_residual h
    rw [Fintype.card_fin]
    change _ = 2
    omega
  exact ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivOfCardEq hc)).trans XY.complexCoord⟩

variable {I E : Type} [Fintype I] [Fintype E]

/-- For each site `o` the entrywise product of the matrix of ordinary pairs
and the matrix of pairs seen by the square at `o` is positive semidefinite. -/
theorem square_nonneg (h : i ≠ j) (hN : (N : ℕ) ≤ 4) (u v : E → I) {J : E → ℝ} (hJ : 0 ≤ J)
    (o : I) (f : I → ℝ) :
    0 ≤ ∑ a, ∑ b, f a * f b *
      (mean (exchange (N := N) u v J) (fun σ => (coord i j (σ a) * conj (coord i j (σ b))).re) *
        mean (exchange (N := N) u v J) (fun σ =>
          (coord i j (σ o)^2 * conj (coord i j (σ a)) * conj (coord i j (σ b))).re)) := by
  have hc := card_residual h
  rcases hN.lt_or_eq with h3 | h4
  · have : Subsingleton (Residual i j) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact block_nonneg u v J h line_block hJ f o
  · obtain ⟨e⟩ := exists_plane h h4
    exact block_nonneg u v J h (plane_block e) hJ f o

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end
