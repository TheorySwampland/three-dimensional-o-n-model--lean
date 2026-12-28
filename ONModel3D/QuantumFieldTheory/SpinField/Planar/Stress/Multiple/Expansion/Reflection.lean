module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Reflection.Pair

/-! Plane reflection positivity of the mixed kernel, obtained by
first refining the mesh and then shrinking the common physical width.
Only the actual lattice and width limits at distinct points are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

open NonGaussian MeasureTheory Fixed.Construction
open ScalarStressKernel

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {Δ B : ℝ}

theorem kernel_positive (hν : IsFreeBoundaryState betaChi ν)
    (hL : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n),
      Function.Injective v → LatticeLimit ν z Δ B l v)
    (hW : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n),
      Function.Injective v → WidthLimit ν z Δ B l v) :
    (Multiple.kernel ν z Δ B).IsReflectionPositive := by
  intro n u c
  have ht (i j : Fin n) : Tendsto (fun r => reflectedPairing (read ν z Δ B r) (u i) (u j))
      (𝓝[>] 0) (𝓝 (reflectedPairing (Multiple.kernel ν z Δ B) (u i) (u j))) :=
    hW _ (Fin.append (transform Mirror.frame ∘ (u i).label) (u j).label) _
      (Mirror.reflected_distinct (u i) (u j))
  refine ge_of_tendsto (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (ht i j).const_mul (c i * c j)) ?_
  have hl := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    Reflection.pairing_limit hL (u i) (u j)
  filter_upwards [hl, Reflection.pairing_nonneg hν z Δ B u c] with r hr he
  exact ge_of_tendsto (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (hr i j).const_mul (c i * c j)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
