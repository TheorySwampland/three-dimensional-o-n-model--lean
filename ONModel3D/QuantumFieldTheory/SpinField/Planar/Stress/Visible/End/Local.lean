module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Regular

/-! Ordinary finite combinations as local square-integrable
observables. The local subspace at the origin permits windows
meeting the center of the reflecting ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} [Fintype ι] [Fintype κ] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Shear.Net (localSpace Inside)
open Shear.Net.Window (raw inner_raw)
open Shear.Net.Law (product_ae)

theorem Block.place_id (a : Block) (Δ : ℝ) : a.place Δ unitWidth 0 = a := by
  have he : placeTest Δ unitWidth 0 ∘ a.f = a.f := by
    funext i
    apply SchwartzMap.ext
    intro y
    simpa only [Function.comp_apply, add_zero] using placeTest_unit Δ 0 (a.f i) y
  simp only [place, map, he]

theorem Block.InRegion.local_mem {a : Block}
    (ha : a.InRegion {z | radius z < 1}) (hm : WardMoments μ) :
    raw hm a ∈ localSpace μ 0 1 := by
  have hs (i : Fin a.n) : Inside 0 1 (a.tests i) := by
    refine ⟨tests_compact ha.compact i, fun z hz => ?_⟩
    rw [sub_zero]
    exact ha.subset i (tsupport_comp_subset
      (g := fun v : ℝ => v • EuclideanSpace.single (a.l i) (1:ℝ)) (zero_smul _ _) (a.f i) hz)
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨a.n, a.tests, hs, product_ae hm a.tests⟩)

namespace Table

variable {A : Table ι} {B : Table κ}

def ordinary (hm : WardMoments μ) (A : Table ι) : Shear.Net.Space μ :=
  ∑ i, A.coeff i • raw hm (A.term i)

theorem ordinary_pair (hm : WardMoments μ) (A : Table ι) (B : Table κ) :
    ⟪ordinary hm A, ordinary hm B⟫_ℝ = ∫ φ, A.value φ * B.value φ ∂μ.toMeasure := by
  simp_rw [← value_join]
  rw [expectation hm]
  simp only [ordinary, sum_inner, join, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  exact congrArg (A.coeff i * B.coeff j * ·) (inner_raw hm (A.term i) (B.term j))

theorem ordinary_mem (hm : WardMoments μ) (ha : A.InRegion {z | radius z < 1}) :
    ordinary hm A ∈ localSpace μ 0 1 :=
  Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ (A.coeff i) ((ha i).local_mem hm)

def localValue (hm : WardMoments μ) (A : Table ι) (ha : A.InRegion {z | radius z < 1}) :
    localSpace μ 0 1 := ⟨ordinary hm A, ordinary_mem hm ha⟩

theorem ordinary_norm (hm : WardMoments μ) (A : Table ι) (B : Table κ) :
    ‖ordinary hm (A.join B)‖ ≤ normFour μ A * normFour μ B := by
  apply le_of_sq_le_sq _ (mul_nonneg (normFour_nonneg μ A) (normFour_nonneg μ B))
  rw [← real_inner_self_eq_norm_sq, ordinary_pair]
  simp_rw [← sq]
  exact square_join hm A B

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
