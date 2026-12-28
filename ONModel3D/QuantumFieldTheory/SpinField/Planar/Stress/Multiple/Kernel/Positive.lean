module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Compact

/-!
# The positive-width lattice limit for mixed words

The tensor slots are put first by a finite permutation. On all
sufficiently small physical widths their lattice approximation
is independent of the chosen representatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open Fixed Fixed.Construction
open Fixed.Shell.Visitor (physical width)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B r : ℝ} {k m n : ℕ}

open Expansion.Compact (lattice radii side observed stressWord packed lattice_matched)
open Fixed.Construction.ContactGrid (spinWord)

theorem product_arrange (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B r : ℝ) (j : ℕ) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    (u : Fin (k+m) → Site) :
    product ν z Δ B r j (arrange A l) u =
      lattice ν z Δ B (integerMesh j) (radii (fun _ : Fin k => r) (integerMesh j))
        (Splitting.symmetricPart ∘ A) l u := by
  apply integral_congr_ae
  filter_upwards with σ
  simp only [arrange,Fin.prod_univ_add,Fin.append_left,Fin.append_right,Function.comp_apply,
    factor,radii,side,stressWord,spinWord]

theorem small_arrange (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (A : Fin k → Tensor) (l : Fin m → Fin 2) {v : Config 2 (k+m)}
    (hv : Function.Injective v) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u : ℕ → Fin (k+m) → Site,
      Tendsto (fun j => position (integerMesh j) ∘ u j) atTop (𝓝 v) →
      Tendsto (fun j => product ν z Δ B r j (arrange A l) (u j)) atTop
        (𝓝 (packed K Δ B (Splitting.symmetricPart ∘ A) (fun _ => r) l v)) := by
  obtain ⟨a,ha,_,hs⟩ := compact_spaced (L := {v}) isCompact_singleton
    (by simpa using hv)
  have hd := (hs v rfl).data ha
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (by positivity : 0 < 2*a))] with r hr hu u ht
  have hc := hd.clear (w := fun _ => r) (fun _ => ⟨hr,hu.le⟩)
  have hm := lattice_matched hν hS h integerMesh_vanishing
    (Splitting.symmetricPart ∘ A) l B (fun _ => hr) hc
  simp only [product_arrange]
  exact hm.limit [] u ht

theorem read_arrange (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (A : Fin k → Tensor) (l : Fin m → Fin 2) {v : Config 2 (k+m)}
    (hv : Function.Injective v) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), read ν z Δ B r (k+m) (arrange A l) v =
      packed K Δ B (Splitting.symmetricPart ∘ A) (fun _ => r) l v := by
  filter_upwards [small_arrange hν hS h B A l hv] with r hr
  exact (hr _ (tendsto_meshConfig v)).limUnder_eq

theorem lattice_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (n : ℕ) (s : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n)
    (hv : Function.Injective v) : LatticeLimit ν z Δ B s v := by
  obtain ⟨k,m,e,A,l,he⟩ := order s
  apply LatticeLimit.of_reindex e
  rw [he]
  have hi := hv.comp e.injective
  filter_upwards [small_arrange hν hS h B A l hi,read_arrange hν hS h B A l hi]
    with r hr he u hu
  rw [he]
  exact hr u hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
