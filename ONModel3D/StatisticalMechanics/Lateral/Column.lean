module

public import ONModel3D.StatisticalMechanics.Lateral.Terminal

/-! The free-column expectation of a finite product of weighted edges
with two buffers, ising-ii/lateral.md, lines 16–28, and
os/vector/surface.md, lines 78–88. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory Prism

variable {N : ℕ+} {ρ : ProbabilityMeasure (SpinConfiguration N)}
  {β : ℝ} {k : Fin 3} {B : Finset Site}

theorem column_numerator (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (U : ℤ → C(Pattern N B × Pattern N B,ℝ)) (s : ℤ) (n i j : ℕ) :
    (∫ σ, product k B U s n σ * freeWeight β (column k B (s-i) (i+n+j)) σ ∂ρ.toMeasure) =
      let A := spin N B hβ
      A.pairing (A.state i) (run A U s n (A.state j)) := by
  cases n with
  | zero =>
    simp only [product_zero, ContinuousMap.one_apply, one_mul, Nat.add_zero,
      integral_column hρ hβ hB, run_zero, Transfer.state_pairing]
  | succ n =>
    let H := run (spin N B hβ) U (s+1) n ((spin N B hβ).state j)
    have he := terminal_step hρ hβ hB U (s-i) i n j 1 H
      (by simpa only [sub_add_cancel] using terminal hρ hβ hB U (s+1) n j)
    simpa only [sub_add_cancel, ContinuousMap.one_apply, one_mul, H,
      show i+1+(n+j) = i+(n+1)+j by omega, run_succ, Transfer.pairing, spin_ρ] using he

theorem column_integral (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (U : ℤ → C(Pattern N B × Pattern N B,ℝ)) (s : ℤ) (n i j : ℕ)
    (τ : SpinConfiguration N) :
    (∫ σ, product k B U s n σ ∂(volumeLaw β (column k B (s-i) (i+n+j)) 0 τ).toMeasure) =
      let A := spin N B hβ
      A.pairing (A.state i) (run A U s n (A.state j)) / A.partition (i+n+j) := by
  obtain ⟨ρ, hρ⟩ := exists_gibbs N 0
  have hsub : column k B s n ⊆ column k B (s-i) (i+n+j) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := mem_column.mp hx
    exact mem_column.mpr ⟨i+r, by omega, by rwa [show s - (i : ℤ) + ↑(i+r) = s + r by omega]⟩
  rw [integral_volume_of_reference hρ β _ τ (product k B U s n)
    ((depends_product k B U s n).mono (Finset.coe_subset.mpr hsub)),
    integral_column hρ hβ hB, column_numerator hρ hβ hB]

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
