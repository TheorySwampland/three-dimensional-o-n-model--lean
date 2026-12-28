module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube

/-! # Three left plane rotations and a diagonal sign matrix in dimension three -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open scoped InnerProductSpace

theorem turn_plane_other {t j i : Fin 3} (h : t ≠ j) (θ : ℝ) (x : Point 2)
    (hi : i ≠ t) (hj : i ≠ j) : turn (plane h θ) x i = x i := by
  rw [turn_plane]
  change planeTurn (N := 3) t j θ (WithLp.toLp 2 x) i = _
  change (if i = t then Real.cos θ * x t + Real.sin θ * x j
    else if i = j then Real.cos θ * x j - Real.sin θ * x t else x i) = x i
  simp [hi,hj]

private theorem annihilate {t j : Fin 3} (h : t ≠ j) (x : Point 2) :
    ∃ θ : ℝ, turn (plane h θ) x j = 0 := by
  let f := fun θ : ℝ => Real.cos θ * x j - Real.sin θ * x t
  have hc : Continuous f := by unfold f; fun_prop
  have hm : 0 ∈ f '' Set.Icc 0 Real.pi := by
    rcases le_total (x j) 0 with hj | hj
    · apply intermediate_value_Icc Real.pi_pos.le hc.continuousOn
      simp [f, hj]
    · apply intermediate_value_Icc' Real.pi_pos.le hc.continuousOn
      simp [f, hj]
  obtain ⟨θ, _, hθ⟩ := hm
  exact ⟨θ, (turn_plane_second h θ x).trans hθ⟩

private def basis (i : Fin 3) : Point 2 := Pi.single i 1

private theorem basis_apply (i : Fin 3) : basis i i = 1 := Pi.single_eq_same _ _
private theorem basis_other {i j : Fin 3} (h : i ≠ j) : basis i j = 0 :=
  Pi.single_eq_of_ne h.symm _

private theorem dot_basis (g : SpinGroup 3) (x : Point 2) (i : Fin 3) :
    ∑ j, turn g x j * turn g (basis i) j = x i := by
  let L := Unitary.linearIsometryEquiv g
  have hh := L.inner_map_map (WithLp.toLp 2 (basis i)) (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct] at hh
  change ∑ j, turn g x j * star (turn g (basis i) j) =
    ∑ j, x j * star (basis i j) at hh
  simpa [basis, Pi.single_apply, mul_ite] using hh

private theorem sign_of_column (g : SpinGroup 3) (i : Fin 3)
    (h : ∀ j, i ≠ j → turn g (basis i) j = 0) :
    ∃ b : Bool, ∀ x : Point 2, turn g x i = (direction b : ℝ) * x i := by
  have he (x : Point 2) : turn g x i * turn g (basis i) i = x i := by
    have hd := dot_basis g x i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by
      rw [h j hj.symm, mul_zero])] at hd
    exact hd
  have hs : turn g (basis i) i ^ 2 = 1 :=
    (sq _).trans ((he (basis i)).trans (basis_apply i))
  rcases sq_eq_one_iff.mp hs with h₁ | h₁
  · exact ⟨true, fun x => by simpa [direction, h₁] using he x⟩
  · refine ⟨false, fun x => ?_⟩
    rw [← he x, h₁]
    simp [direction]

private theorem triangular (g : SpinGroup 3)
    (hx : turn g (basis 0) 1 = 0) (hy : turn g (basis 0) 2 = 0)
    (hz : turn g (basis 1) 2 = 0) :
    ∃ s : Fin 3 → Bool, ∀ x, turn g x = turn (Grid.Cube.frame 1 s) x := by
  obtain ⟨b₀, h₀⟩ := sign_of_column g 0 (by
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact hx
    · exact hy)
  obtain ⟨b₁, h₁⟩ := sign_of_column g 1 (by
    intro j hj
    fin_cases j
    · change turn g (basis 1) 0 = 0
      rw [h₀, basis_other (by decide : (1:Fin 3) ≠ 0), mul_zero]
    · exact (hj rfl).elim
    · exact hz)
  obtain ⟨b₂, h₂⟩ := sign_of_column g 2 (by
    intro j hj
    fin_cases j
    · change turn g (basis 2) 0 = 0
      rw [h₀, basis_other (by decide : (2:Fin 3) ≠ 0), mul_zero]
    · change turn g (basis 2) 1 = 0
      rw [h₁, basis_other (by decide : (2:Fin 3) ≠ 1), mul_zero]
    · exact (hj rfl).elim)
  refine ⟨![b₀,b₁,b₂], fun x => ?_⟩
  funext i
  rw [Grid.Cube.coord]
  fin_cases i
  · exact h₀ x
  · exact h₁ x
  · exact h₂ x

/-- Eliminate the three entries below the diagonal without dividing by
any pivot. The diagonal entries may have either sign. -/
theorem eliminate (g : SpinGroup 3) :
    ∃ a b c : ℝ, ∃ s : Fin 3 → Bool, ∀ x : Point 2,
      turn (plane (by decide : (1:Fin 3) ≠ 2) c *
        (plane (by decide : (0:Fin 3) ≠ 1) b *
          (plane (by decide : (0:Fin 3) ≠ 2) a * g))) x =
        turn (Grid.Cube.frame 1 s) x := by
  have h₀₂ : (0:Fin 3) ≠ 2 := by decide
  have h₀₁ : (0:Fin 3) ≠ 1 := by decide
  have h₁₂ : (1:Fin 3) ≠ 2 := by decide
  obtain ⟨a, ha⟩ := annihilate h₀₂ (turn g (basis 0))
  let u := plane h₀₂ a * g
  have hu : turn u (basis 0) 2 = 0 := ha
  obtain ⟨b, hb⟩ := annihilate h₀₁ (turn u (basis 0))
  let v := plane h₀₁ b * u
  have hv₁ : turn v (basis 0) 1 = 0 := hb
  have hv₂ : turn v (basis 0) 2 = 0 :=
    (turn_plane_other h₀₁ b _ h₀₂.symm h₁₂.symm).trans hu
  obtain ⟨c, hc⟩ := annihilate h₁₂ (turn v (basis 1))
  refine ⟨a,b,c, triangular (plane h₁₂ c * v) ?_ ?_ hc⟩
  · rw [Grid.turn_mul, turn_plane_first, hv₁, hv₂, mul_zero, mul_zero, add_zero]
  · rw [Grid.turn_mul, turn_plane_second, hv₁, hv₂, mul_zero, mul_zero, sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
