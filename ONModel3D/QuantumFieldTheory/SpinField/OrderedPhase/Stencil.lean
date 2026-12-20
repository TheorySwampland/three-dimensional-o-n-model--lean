module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.StencilTaylor
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.StencilWindow
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardGrid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.ScalarSource

/-! The centered second difference approximates the negative spatial
Laplacian uniformly. Its discrete sum vanishes, so the centering vector
can also be subtracted in the Dirichlet observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Critical (RealTest)
open Infrared

variable {N : ℕ+}

theorem samplePoint_add_step (R : Scale) (x : Site) (i : Fin 3) :
    samplePoint R (x + step i) = samplePoint R x + R.val⁻¹ • (Pi.single i 1 : Point 2) := by
  rw [add_comm (samplePoint R x),← sub_eq_iff_eq_add]
  exact samplePoint_step R i x

theorem samplePoint_sub_step (R : Scale) (x : Site) (i : Fin 3) :
    samplePoint R (x - step i) = samplePoint R x - R.val⁻¹ • (Pi.single i 1 : Point 2) := by
  have h := samplePoint_add_step R (x-step i) i
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem exists_stencil_error_bound (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Scale) (x : Site),
      |scalarLaplace (compactSample R f hf) x - R.val⁻¹ ^ 2 *
        negativeLaplace f (samplePoint R x)| ≤ C * R.val⁻¹ ^ 3 := by
  obtain ⟨C,hC,H⟩ := exists_stencil_taylor_bound f
  refine ⟨3*C,by positivity,?_⟩
  intro R x
  simp only [scalarLaplace_apply,compactSample_apply,samplePoint_add_step,samplePoint_sub_step,
    negativeLaplace_apply,mul_neg,sub_neg_eq_add,Finset.mul_sum,← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
    (fun i _ => H (samplePoint R x) R.val⁻¹ (inv_pos.mpr R.property) i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_assoc] using hs

def stencilSource (R : Scale) (b : SpinSpace N) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) : Source N :=
  (R.val ^ (-(1/2 : ℝ))) • scalarSource (compactSample R f hf) b

theorem scalarLaplace_centered (a : Site →₀ ℝ) (b v : SpinSpace N)
    (σ : SpinConfiguration N) {S : Finset Site} (hs : (scalarLaplace a).support ⊆ S) :
    couple (laplace (scalarSource a b)) σ =
      ∑ x ∈ S, scalarLaplace a x * ⟪b,(σ x).val - v⟫_ℝ := by
  have hz : ∑ x ∈ S, scalarLaplace a x = 0 := by
    rw [← sum_scalarLaplace a]
    exact (Finset.sum_subset hs fun x _ hx => Finsupp.notMem_support_iff.mp hx).symm
  rw [laplace_scalarSource,couple,pair_eq_sum _ _ ((scalarSource_support _ _).trans hs)]
  simp only [scalarSource_apply,real_inner_smul_left,inner_sub_right,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,hz,zero_mul,sub_zero]

theorem stencil_expansion (R : Scale) (b v : SpinSpace N) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) (σ : SpinConfiguration N) :
    couple (laplace (stencilSource R b f hf)) σ =
      R.val ^ (-(1/2 : ℝ)) * ∑ x ∈ stencilWindow R f hf,
        scalarLaplace (compactSample R f hf) x * ⟪b,(σ x).val - v⟫_ℝ := by
  rw [stencilSource,map_smul,couple_smul,scalarLaplace_centered _ _ v σ
    ((scalarLaplace_support _).trans (neighborhood_subset_stencilWindow R f hf))]

theorem fluctuation_expansion (R : Scale) (b v : SpinSpace N) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) (σ : SpinConfiguration N) :
    fluctuation v R σ (directionTest b (negativeLaplace f)) =
      R.val ^ (-(1/2 : ℝ)) * ∑ x ∈ stencilWindow R f hf,
        (R.val⁻¹ ^ 2 * negativeLaplace f (samplePoint R x)) * ⟪b,(σ x).val - v⟫_ℝ := by
  have h := (isFluctuation v R).2 σ (directionTest b (negativeLaplace f))
  have hp : R.val ^ (-(5 : ℝ) / 2) = R.val ^ (-(1/2 : ℝ)) * R.val⁻¹ ^ 2 := by
    rw [inv_pow,← Real.rpow_natCast,← Real.rpow_neg R.property.le,← Real.rpow_add R.property]
    congr 1
    norm_num
  rw [← h.tsum_eq,tsum_eq_sum (s := stencilWindow R f hf),Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro x _
    change R.val ^ (-(5 : ℝ)/2) *
      ⟪directionTest b (negativeLaplace f) (samplePoint R x),(σ x).val - v⟫_ℝ = _
    rw [directionTest_apply,real_inner_smul_left,hp]
    ring
  · intro x hx
    have hn := mt (@negativeLaplace_support_subset_stencilWindow R f hf x) hx
    have hz := Finsupp.notMem_support_iff.mp hn
    rw [compactSample_apply] at hz
    change R.val ^ (-(5 : ℝ)/2) *
      ⟪directionTest b (negativeLaplace f) (samplePoint R x),(σ x).val - v⟫_ℝ = 0
    rw [directionTest_apply,hz,zero_smul,inner_zero_left,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
