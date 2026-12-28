module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Masked

/-! Separated lattice convergence integrates against joint compact tests.
Only the empty difference list is used, at one tensor and any number
of magnetic insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n : ℕ} {a : ℕ → Spacing} {W : Part → Width}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor} {m : Config 2 (n+1) → ℝ}

theorem tendsto_weighted_word (ha : Vanishing a)
    (h : Separated ν Δ B z D (correlations G) a) (hw : ∀ c, Fits D a (W c))
    (hg : G.IsConformal (fun _ => Δ))
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hm : Continuous m) (hd : DistinctSupport f A m)
    (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) :
    Tendsto (fun k => gridSum (a k) (testWeight f A m l t)
      (word ν Δ B z D (a k) k (slots W l t))) atTop (𝓝 (∫ y, density G f A m l t y)) := by
  have hcompact := compact_testWeight hf hA m l t
  refine tendsto_gridSum ha (continuous_testWeight hA hm f l t) hcompact (hd l t)
    (hg.smooth _ _).continuousOn ?_
  intro δ hδ
  have he := h _ _ (slots_allowed hw l t) [] _ hcompact (hd l t) δ hδ
  simp only [differences, derivatives, List.foldr_nil, correlations, slots_coefficient, one_mul] at he
  rw [← slots_label W l t]
  exact he

/-- With a fixed cutoff, all magnetic colors and tensor polarizations give
the corresponding continuum integral. -/
theorem tendsto_lattice (ha : Vanishing a)
    (h : Separated ν Δ B z D (correlations G) a) (hw : ∀ c, Fits D a (W c))
    (hg : G.IsConformal (fun _ => Δ))
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hm : Continuous m) (hd : DistinctSupport f A m) :
    Tendsto (fun k => lattice ν Δ B z D (a k) k W f A m) atTop
      (𝓝 (integral G f A m)) := by
  rw [integral_eq_sum hg hf hA hm hd]
  exact tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun t _ =>
    tendsto_weighted_word ha h hw hg hf hA hm hd l t

/-- No collision estimate is required when the tensor and all magnetic
windows are mutually separated. -/
theorem tendsto_smeared_of_distinct (hS : IsRawField S) (ha : Vanishing a)
    (h : Separated ν Δ B z D (correlations G) a) (hw : ∀ c, Fits D a (W c))
    (hg : G.IsConformal (fun _ => Δ)) (hi : IsStressInsertion G Δ B T)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hd : ∀ x ∈ tsupport A, ∀ y : Config 2 n, (∀ i, y i ∈ tsupport ⇑(f i)) →
      Function.Injective (Fin.cons x y)) :
    Tendsto (fun k => smeared ν S Δ B z D (a k) k W f A) atTop (𝓝 (T n f A)) := by
  have ht := tendsto_lattice (m := fun _ => 1) ha h hw hg hf hA continuous_const
    (distinctSupport_of_windows hf hA hd)
  rw [(hi.separated n f hf A hA hd).2]
  simp only [smeared_eq_lattice ν Δ B z D hS _ _ W hf hA]
  simpa only [integral, one_mul] using ht

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
