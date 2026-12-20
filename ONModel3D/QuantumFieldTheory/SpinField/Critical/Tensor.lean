module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Distribution
public import NonzeroQFT.OSSymmetry
import NonzeroQFT.OSTensorPower
import SchwartzNuclear.HermiteTensorProduct

/-! The joint Hermite expansion from the tensor argument in IsingI.Cluster,
isolated from the scalar clustering and fourth-moment dependencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open QFTInfra.Foundation Filter GaussianField
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsRealTensor SchwartzTensorDensity)
open scoped Topology

variable {n d : ℕ}

private def flattenPoints (e : Fin n × Fin 3 ≃ Fin d) :
    Config 2 n ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (((LinearEquiv.curry ℝ ℝ (Fin n) (Fin 3)).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm)).toContinuousLinearEquiv).trans
      (EuclideanSpace.equiv (Fin d) ℝ).symm

private def asComplex (n : ℕ) : SchwartzMap (Config 2 n) ℝ →L[ℝ] Test 2 n :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

private def products (n : ℕ) : Submodule ℂ (Test 2 n) :=
  Submodule.span ℂ {g | ∃ f : Fin n → RealTest, IsRealTensor f g}

private theorem hermiteProduct (e : Fin n × Fin 3 ≃ Fin d) (α : MultiIndex d) :
    asComplex n (schwartzDomCongr (flattenPoints e) (schwartzHermiteBasisNd d α)) ∈
      products n := by
  refine Submodule.subset_span ⟨fun i =>
    schwartzDomCongr (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (schwartzHermiteBasisNd 3 (fun j => α (e (i,j)))), fun x => ?_⟩
  have he (i : Fin n) (j : Fin 3) : flattenPoints e x (e (i,j)) = x i j := by
    change x (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 = _
    rw [e.symm_apply_apply]
  change ((∏ k, hermiteFunction (α k) (flattenPoints e x k) : ℝ) : ℂ) =
    ((∏ i, ∏ j, hermiteFunction (α (e (i,j))) (x i j) : ℝ) : ℂ)
  rw [← e.prod_comp (fun k => hermiteFunction (α k) (flattenPoints e x k)),
    Fintype.prod_prod_type]
  simp only [he]

private theorem asComplex_mem (n : ℕ) (u : SchwartzMap (Config 2 (n+1)) ℝ) :
    asComplex (n+1) u ∈ (products (n+1)).topologicalClosure := by
  let e : Fin (n+1) × Fin 3 ≃ Fin (3*n+2+1) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; omega)
  let L : SchwartzMap (EuclideanSpace ℝ (Fin (3*n+2+1))) ℝ ≃L[ℝ]
      SchwartzMap (Config 2 (n+1)) ℝ := schwartzDomCongr (flattenPoints e)
  obtain ⟨f,rfl⟩ := L.surjective u
  have h := ((schwartz_hermite_completeness_nd (3*n+2) f).mapL L.toContinuousLinearMap).mapL
    (asComplex (n+1))
  apply (products (n+1)).isClosed_topologicalClosure.mem_of_tendsto h
  filter_upwards with S
  apply (products (n+1)).le_topologicalClosure
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul, map_smul]
  exact (products (n+1)).smul_of_tower_mem _ (hermiteProduct e _)

/-- Real scalar tensor products span a dense complex subspace, including
the arity-zero tests used for the common vacuum. -/
theorem jointTensorDensity : SchwartzTensorDensity := by
  intro n F
  change F ∈ (products n).topologicalClosure
  cases n with
  | zero =>
    obtain ⟨t,ht⟩ := ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_realTensor 0 Fin.elim0
    have hu : t ∈ products 0 := Submodule.subset_span ⟨Fin.elim0,ht⟩
    have h : F = F 0 • t := by
      ext x
      simp [ht, Subsingleton.elim x (0 : Config 2 0)]
    rw [h]
    exact (products 0).le_topologicalClosure ((products 0).smul_mem _ hu)
  | succ n =>
    let u := F.postcompCLM Complex.reCLM
    let v := F.postcompCLM Complex.imCLM
    have h : F = asComplex (n+1) u + Complex.I • asComplex (n+1) v := by
      ext x
      change F x = ((F x).re : ℂ) + Complex.I * ((F x).im : ℂ)
      rw [mul_comm Complex.I, Complex.re_add_im]
    rw [h]
    exact add_mem (asComplex_mem n u)
      ((products (n+1)).topologicalClosure.smul_mem _ (asComplex_mem n v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
