module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Space
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Abel

/-! Use fixed finitely many unit vectors to choose a multilinear
representative of each homogeneous reading. The choice preserves every
diagonal and works also in degree zero and dimension zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Module Meet.Weight NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

structure Sampling (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) where
  n : ℕ
  point : Fin n → X
  small : ∀ i, ‖point i‖ ≤ 1
  restore : (Fin n → ℝ) →L[ℝ] Coeff X ℝ k
  diagonal : ∀ (f : Coeff X ℝ k) (x : X),
    restore (fun i => f (fun _ => point i)) (fun _ => x) = f (fun _ => x)

private theorem finite_coeff (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (k : ℕ) : FiniteDimensional ℝ (Coeff X ℝ k) := by
  let b := finBasis ℝ X
  let L : Coeff X ℝ k →ₗ[ℝ] ((Fin k → Fin (finrank ℝ X)) → ℝ) :=
    { toFun := fun f v => f (fun i => b (v i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective L fun f g h => ?_
  exact ContinuousMultilinearMap.toMultilinearMap_injective
    (Module.Basis.ext_multilinear (fun _ => b) fun v => congrFun h v)

private theorem extend_diag (f g : Coeff X ℝ k)
    (h : ∀ x : X, ‖x‖ ≤ 1 → f (fun _ => x) = g (fun _ => x)) (x : X) :
    f (fun _ => x) = g (fun _ => x) := by
  have hu : ‖normalize x‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    exact (norm_normalize hx).le
  have h₁ (u : Coeff X ℝ k) :
      u (fun _ => x) = ‖x‖^k • u (fun _ => normalize x) := by
    simpa only [norm_smul_normalize, Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      u.map_smul_univ (fun _ => ‖x‖) (fun _ => normalize x)
  rw [h₁ f,h₁ g,h _ hu]

theorem sampling (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (k : ℕ) : Nonempty (Sampling X k) := by
  classical
  let _ := finite_coeff X k
  let φ (x : {x : X // ‖x‖ ≤ 1}) : Coeff X ℝ k →ₗ[ℝ] ℝ :=
    { toFun := fun f => f (fun _ => x.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let n := finrank ℝ (Submodule.span ℝ (Set.range φ))
  obtain ⟨u,hu,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range φ)
  choose v hv using hu
  let L : Coeff X ℝ k →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi u
  obtain ⟨g,hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨G,hG⟩ := g.exists_extend
  refine ⟨n,fun i => (v i).val,fun i => (v i).property,G.toContinuousLinearMap,?_⟩
  intro f
  have he : (fun i => f (fun _ => (v i).val)) = L f := by
    funext i
    exact LinearMap.congr_fun (hv i) f
  rw [he]
  change ∀ x, G (L f) (fun _ => x) = f (fun _ => x)
  refine extend_diag _ _ fun x hx => ?_
  have hl : L (G (L f)) = L f := by
    have h₁ : G (L f) = g (L.rangeRestrict f) := LinearMap.congr_fun hG (L.rangeRestrict f)
    rw [h₁]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (L.rangeRestrict f))
  let d : (Coeff X ℝ k →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => z (G (L f)) - z f
      map_add' := fun z w => by simp only [LinearMap.add_apply]; abel
      map_smul' := fun c z => by simp only [LinearMap.smul_apply,RingHom.id_apply,smul_sub] }
  have hi : Submodule.span ℝ (Set.range φ) ≤ LinearMap.ker d := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrFun hl i))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp
    (hi (Submodule.subset_span (Set.mem_range_self (f := φ) ⟨x,hx⟩))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
