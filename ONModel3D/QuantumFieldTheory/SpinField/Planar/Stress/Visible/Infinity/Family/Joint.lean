module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Collection

/-! # Specializing joint limits to a stress in a finite polarization basis -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open QFTInfra.LatticeMaximalCorrelation (shift)
open Shell.Visitor (Schedule physical)
open Visitor (field unitShell)
open Construction.Mesh.Grid (centered)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {m : ℕ} {n : ℕ → ℕ} {Y : Fin m → PointSource n} {y : Config 2 m}
    {R : ℕ → ℕ+} {Δ B C : ℝ} {F : Tensor → Point 2 → ℝ}

open Insertion (pair sum_pair)

variable {ι : Type} {V : ι → PointSource n} {H : PointSource.Collection ι}

private theorem physical_expansion (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing)
    (w : ℕ+) (σ : SpinConfiguration 2) {A : Tensor} (hA : A.IsSymm) :
    physical Δ B z b w A σ = ∑ t : Fin 3 × Fin 3,
      A t.1 t.2 / 2 * physical Δ B z b w (pair t) σ := by
  have hl : IsLinearMap ℝ (fun Q => physical Δ B z b w Q σ) := by
    constructor
    · intro Q U
      simp only [physical,stress,weight_add,add_mul,Finset.sum_add_distrib,mul_add]
    · intro c Q
      simp only [Visitor.physical_smul,Pi.smul_apply]
  let L := hl.mk' _
  change L A = ∑ t : Fin 3 × Fin 3, (A t.1 t.2 / 2) • L (pair t)
  conv_lhs => rw [← sum_pair A hA,map_sum]
  simp only [map_smul]

private theorem product_expansion (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing) (w : ℕ+)
    (Z : Fin m → Observable) (hZ : ∀ i, IsBoundedObservable (Z i))
    (x : Site) (v : Fin m → Site) {A : Tensor} (hA : A.IsSymm) :
    Transfer.productWord ν (Fin.cons (physical Δ B z b w A) Z) (Fin.cons x v) =
      ∑ t : Fin 3 × Fin 3, A t.1 t.2 / 2 *
        Transfer.productWord ν (Fin.cons (physical Δ B z b w (pair t)) Z) (Fin.cons x v) := by
  have hi (t : Fin 3 × Fin 3) := (((IsBoundedObservable.of_continuous
    (Shell.Visitor.physical_continuous Δ B z b w (pair t))).translate x).mul
      (Transfer.group_bounded hZ v Finset.univ)).integrable ν
  simp only [Transfer.productWord,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [physical_expansion Δ B z b w _ hA,Finset.sum_mul,mul_assoc]
  · exact fun t _ => (hi t).const_mul (A t.1 t.2 / 2)

/-- The joint family need only contain the nine symmetric matrix pairs.
The label equality is required at the level of observations, so that
chosen support radii are immaterial. -/
theorem Sampled.of_joint (hn : Tendsto n atTop atTop)
    (hs : Schedule Δ B z (mesh ∘ n) R C) (hj : PointSource.Joint ν V H)
    (label : Fin 3 × Fin 3 → ι)
    (hlabel : ∀ t, (V (label t)).X = (PointSource.stress hn hs (pair t)).X)
    (l : Fin m → ι) (hy : Function.Injective y) :
    Sampled ν hn hs (V ∘ l) y
      (fun A x => ∑ t : Fin 3 × Fin 3,
        A t.1 t.2 / 2 * H (m+1) (Fin.cons (label t) l) (Fin.cons x y)) := by
  intro A hA x hx ξ hξ
  have hi : Function.Injective (Fin.cons x y) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i,he⟩ => hx i he.symm,hy⟩
  let v j := Stencil.site (mesh (n j)) ∘ y
  let u (j : ℕ) : Fin (m+1) → Site := Fin.cons (ξ j) (v j)
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hu : Tendsto (fun j => position (mesh (n j)) ∘ u j) atTop
      (𝓝 (Fin.cons x y : Config 2 (m+1))) := by
    simp only [u,Stencil.position_cons]
    exact Stencil.tendsto_cons hξ (Stencil.tendsto_config ha (tendsto_const_nhds (x := y)))
  have hb (j : ℕ) (i : Fin m) := (V (l i)).bounded j
  have he (j : ℕ) (t : Fin 3 × Fin 3) :
      (fun i : Fin (m+1) => (V ((Fin.cons (label t) l : Fin (m+1) → ι) i)).X j) =
        Fin.cons (physical Δ B z (mesh (n j)) (R j) (pair t)) (fun i => (V (l i)).X j) := by
    funext i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero,hlabel,PointSource.stress]
    | succ i => simp only [Fin.cons_succ]
  refine (tendsto_finsetSum Finset.univ fun t (_ : t ∈ Finset.univ) =>
    (hj.tendsto (Fin.cons (label t) l) hi hu).const_mul (A t.1 t.2 / 2)).congr fun j => ?_
  simp only [PointSource.reading,he,Function.comp_apply]
  exact (product_expansion ν Δ B z (mesh (n j)) (R j) _ (hb j) (ξ j) (v j) hA).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
