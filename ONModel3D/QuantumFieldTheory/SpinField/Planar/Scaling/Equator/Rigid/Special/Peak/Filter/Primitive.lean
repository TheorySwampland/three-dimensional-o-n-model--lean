module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Closed
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Solve the finite-dimensional normal equation in the layer below a
closed triple. The remaining triple is annihilated by the contracted
lowering operator and hence vanishes in every positive degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ladder

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : ℝ → Submodule ℂ H} (L : Ladder E) {d : ℝ} {u : Fin 3 → H}

theorem grade_down {x : H} (hx : x ∈ E (d-1)) (i : Fin 3) :
    L.P (d-1) i x ∈ E d := by
  simpa only [sub_add_cancel] using L.grade hx i

private def normal (d : ℝ) : E (d-1) →ₗ[ℂ] E (d-1) where
  toFun z := ⟨∑ i, L.K d i (L.P (d-1) i z),
    (E _).sum_mem fun i _ => L.lower (L.grade_down z.property i) i⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, Finset.sum_add_distrib]
  map_smul' a x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, map_smul, Finset.smul_sum, RingHom.id_apply]

private theorem normal_zero (z : E (d-1)) (hz : ⟪z,L.normal d z⟫_ℂ = 0) :
    ∀ i, L.P (d-1) i z = 0 := by
  change ⟪(z:H), ∑ i, L.K d i (L.P (d-1) i z)⟫_ℂ = 0 at hz
  have h := congrArg Complex.re hz
  simp only [inner_sum, ← L.pair, Complex.re_sum, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at h
  intro i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖L.P (d-1) j z‖)).mp h i (Finset.mem_univ i)))

private theorem normal_solution [FiniteDimensional ℂ (E (d-1))] (hu : ∀ i, u i ∈ E d) :
    ∃ z ∈ E (d-1), (∑ i, L.K d i (L.P (d-1) i z)) = ∑ i, L.K d i (u i) := by
  let y : E (d-1) := ⟨∑ i, L.K d i (u i), (E _).sum_mem fun i _ => L.lower (hu i) i⟩
  let T := L.normal d
  have hy : y ∈ T.range := by
    rw [← T.range.orthogonal_orthogonal]
    intro z hz
    have hv := L.normal_zero z ((T.range.mem_orthogonal' z).mp hz _ ⟨z,rfl⟩)
    change ⟪(z:H), ∑ i, L.K d i (u i)⟫_ℂ = 0
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← L.pair, hv, inner_zero_left]
  obtain ⟨z,hz⟩ := hy
  exact ⟨z,z.property,congrArg Subtype.val hz⟩

/-- Closed triples are genuine gradients, with no restriction on the
internal representation or its multiplicity. -/
theorem primitive [FiniteDimensional ℂ (E (d-1))] (hd : 0 < d)
    (hu : ∀ i, u i ∈ E d) (hc : L.Closed d u) :
    ∃ z ∈ E (d-1), ∀ i, u i = L.P (d-1) i z := by
  obtain ⟨z,hz,he⟩ := L.normal_solution hu
  let v (i : Fin 3) := u i - L.P (d-1) i z
  have hv (i) : v i ∈ E d := (E _).sub_mem (hu i) (L.grade_down hz i)
  have hc' : L.Closed d v := by
    intro i j
    have hp := L.commute hz i j
    rw [sub_add_cancel] at hp
    simp only [v, map_sub, hc i j, hp]
  have h₀ : ∑ i, L.K d i (v i) = 0 := by
    simp only [v, map_sub, Finset.sum_sub_distrib, he, sub_self]
  exact ⟨z,hz,fun i => sub_eq_zero.mp (L.closed_zero hd hv hc' h₀ i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ladder
end
