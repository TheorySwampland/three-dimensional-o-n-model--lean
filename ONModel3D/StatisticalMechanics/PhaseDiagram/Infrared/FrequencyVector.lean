module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.FrequencyBound

/-! For vector sources, summing the scalar estimate over coordinates costs
no dimension factor. Apply the triangle inequality after taking absolute
values of all coordinates at each site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open StatMech.FrontierA

theorem sum_sq_sum_abs_coordinate_le {T : Type} [Fintype T] {N : ℕ+} (u : T → SpinSpace N) :
    (∑ j : Fin N, (∑ x, |u x j|)^2) ≤ (∑ x, ‖u x‖)^2 := by
  let v (x : T) : SpinSpace N := WithLp.toLp 2 fun j => |u x j|
  have hnorm (x : T) : ‖v x‖ = ‖u x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← Periodic.sum_coordinate_sq,
      ← Periodic.sum_coordinate_sq]
    exact Finset.sum_congr rfl fun j _ => sq_abs (u x j)
  have hproj (j : Fin N) : (∑ x, v x) j = ∑ x, |u x j| :=
    map_sum (EuclideanSpace.projₗ j) v Finset.univ
  simp only [← hproj,Periodic.sum_coordinate_sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ => hnorm x)

theorem exists_frequencyCost_vector_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ A k : ℕ, 0 < A → 2 * A ≤ isingDyadicSide k →
      ∀ (N : ℕ+) (u : DyadicTorus k → SpinSpace N),
        (∑ j : Fin N, frequencyCost (fun y => u y j)) ≤
          C / (A : ℝ) * (∑ y, ‖u y‖)^2 + C * (A : ℝ)^2 * ∑ y, ‖u y‖^2 := by
  obtain ⟨C,hC,H⟩ := exists_frequencyCost_bound
  refine ⟨C,hC,fun A k hA hk N u => ?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun j : Fin N => fun _ => H A k hA hk (fun y => u y j))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_sq_sum_abs_coordinate_le u) (by positivity)) ?_
  rw [Finset.sum_comm]
  simp only [Periodic.sum_coordinate_sq,le_refl]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
