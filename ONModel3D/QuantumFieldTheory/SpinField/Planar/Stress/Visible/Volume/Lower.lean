module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Selection

/-!
# The determinant at a fixed radial time

Project each column orthogonally to a finite subspace of the band.
The band estimate applied to the projection bounds its norm by the
norm after half the radial evolution. The two equal half steps recover
the original matrix of pairings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t p : ℝ}
    {V W : Submodule ℝ (Space G Δ)} [FiniteDimensional ℝ W]

theorem Lower.projection (h : Lower V p) (hW : W ≤ V) (ht : UnitRadius t)
    (x : Space G Δ) :
    t^p * ‖W.orthogonalProjectionOnto x‖^2 ≤ ‖flow G Δ (Real.sqrt t) x‖^2 := by
  let v := W.orthogonalProjectionOnto x
  have hv := h v (hW v.property) _ ht.sqrt x
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v x] at hv
  change |⟪v,v⟫_ℝ| ≤ ‖v‖ * Real.sqrt t ^ (-p) * ‖flow G Δ (Real.sqrt t) x‖ at hv
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq,mul_assoc] at hv
  rcases eq_or_lt_of_le (norm_nonneg v) with hz | hz
  · change t^p * ‖v‖^2 ≤ _
    rw [← hz,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sq_nonneg _
  have he := le_of_mul_le_mul_left hv hz
  rw [Real.rpow_neg ht.sqrt.1.le,le_inv_mul_iff₀ (Real.rpow_pos_of_pos ht.sqrt.1 _)] at he
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rwa [mul_pow,sq (Real.sqrt t ^ p),← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    Real.mul_self_sqrt ht.1.le] at hh

theorem Lower.determinant (h : Lower V p) (hW : W ≤ V)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (ht : UnitRadius t)
    {k : ℕ} (f : Fin k → Space G Δ)
    (hi : LinearIndependent ℝ (W.orthogonalProjectionOnto ∘ f)) :
    (t^p)^k * (Matrix.gram ℝ (W.orthogonalProjectionOnto ∘ f)).det ≤
      |(Matrix.of fun i j => ⟪f i,flow G Δ t (f j)⟫_ℝ).det| := by
  have hgram : Matrix.gram ℝ (flow G Δ (Real.sqrt t) ∘ f) =
      Matrix.of fun i j => ⟪f i,flow G Δ t (f j)⟫_ℝ := by
    ext i j
    rw [Matrix.gram_apply,Function.comp_apply,Function.comp_apply,Matrix.of_apply,
      flow_inner hc hb ht.sqrt ht.sqrt,Real.mul_self_sqrt ht.1.le]
  rw [← hgram]
  exact (gram_lower (Real.rpow_pos_of_pos ht.1 p) (h.projection hW ht) f hi).trans (le_abs_self _)

theorem Lower.test {X : Type*} {F : X → Space G Δ}
    (h : Lower V p) (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hF : Dense (Submodule.span ℝ (Set.range F) : Set (Space G Δ)))
    {k : ℕ} (hk : (k : Cardinal) ≤ Module.rank ℝ V) :
    ∃ (f : Fin k → X) (d : ℝ), 0 < d ∧ ∀ t : ℝ, UnitRadius t →
      (t^p)^k * d ≤ |(Matrix.of fun i j =>
        ⟪F (f i),flow G Δ t (F (f j))⟫_ℝ).det| := by
  obtain ⟨W,hfd,hW,rfl⟩ := finite_piece hk
  obtain ⟨f,hf⟩ := independent_project hF W
  refine ⟨f,_,(Matrix.posDef_gram_of_linearIndependent hf).det_pos,?_⟩
  exact fun t ht => h.determinant hW hc hb ht (F ∘ f) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
