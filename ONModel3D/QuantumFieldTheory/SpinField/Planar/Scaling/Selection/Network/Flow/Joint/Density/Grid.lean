module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Rung

/-! Specialize the inverse relation while retaining every measured entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open Filter
open scoped Topology Classical Matrix

namespace Block

variable {κ ι J : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [CommRing J] [Algebra ℝ J] (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (π : Separated.Quotient D M →ₐ[ℝ] J)
    {A : (ι → ℝ) → (κ → ℝ) →L[ℝ] κ → ℝ}

def grid (A : (ι → ℝ) → (κ → ℝ) →L[ℝ] κ → ℝ) : Matrix κ κ J :=
  Matrix.of fun i j => π (sample D M (fun z => entry i j (A z)))

theorem inverse {B : κ → κ → (ι → ℝ) → ℝ}
    (hA : AnalyticAt ℝ A 0) (hB : ∀ i j, AnalyticAt ℝ (B i j) 0)
    (h : ∀ᶠ z in 𝓝 0, ∀ i j, ∑ k, B i k z * entry k j (A z) =
      entry i j (1 : (κ → ℝ) →L[ℝ] κ → ℝ)) :
    (Matrix.of fun i j => π (sample D M (B i j))) * grid D M π A = 1 := by
  ext i j
  have ha (k : κ) : AnalyticAt ℝ (fun z => entry k j (A z)) 0 := ((entry k j).analyticAt _).comp hA
  have hs : sample D M (fun z => ∑ k, B i k z * entry k j (A z)) =
      sample D M (fun _ => entry i j (1 : (κ → ℝ) →L[ℝ] κ → ℝ)) :=
    Slot.Grid.congr D M (h.mono fun z hz => hz i j)
  rw [sample_sum D M (g := fun k z => B i k z * entry k j (A z)) (fun k => (hB i k).mul (ha k)),sample_const] at hs
  rw [Matrix.mul_apply,Matrix.one_apply]
  have he (k : κ) := sample_mul D M (hB i k) (ha k)
  simp only [grid,Matrix.of_apply,← map_mul,← map_sum,← he]
  rw [hs,map_smul,map_one π,entry_apply]
  by_cases hi : i = j
  · subst i
    simp
  simp [hi]

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
