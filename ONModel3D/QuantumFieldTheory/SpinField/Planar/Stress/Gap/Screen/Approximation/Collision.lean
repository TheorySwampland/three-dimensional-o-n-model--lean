module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Tuple

/-! # Discarding close pairs in an annular magnetic monomial -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C δ ε : ℝ}
    {k A d r n : ℕ}

open Approximation

/-- Transfer the row estimate to any injective indexing of the allowed tuples. -/
theorem Approximation.SmallRows.image {l : Fin k → Fin 2} {B : ℝ} {ι : Type}
    (h : SmallRows ν A r l B δ ε) (f : ι → Fin k → Site) (hf : Function.Injective f)
    (Y : Finset ι) (p : ι → ℝ) (hy : ∀ x ∈ Y, ∀ i, f x i ∈ box (A*r))
    (hp : ∀ x ∈ Y, |p x| ≤ B^k)
    (hm : ∀ x ∈ Y, ∃ i j, i ≠ j ∧ dist (f x i) (f x j) < δ * r) :
    (∫ σ, |∑ x ∈ Y, p x * ∏ i, (σ (f x i)).val (l i)|^2 ∂ν.toMeasure) ≤ ε^2 := by
  classical
  let q := Function.extend f p 0
  have he (x) : q (f x) = p x := hf.extend_apply _ _ _
  have hh : row l (Y.image f) q =
      fun σ => ∑ x ∈ Y, p x * ∏ i, (σ (f x i)).val (l i) := by
    funext σ
    rw [row, Finset.sum_image hf.injOn]
    simp only [he]
  suffices hb : (∫ σ, |row l (Y.image f) q σ|^2 ∂ν.toMeasure) ≤ ε^2 by rwa [hh] at hb
  refine h _ _ ?_ ?_ ?_
  · intro y h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact hy x hx
  · intro y h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    rw [he]
    exact hp x hx
  · intro y h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact hm x hx

/-- The separation cutoff is chosen before the lattice radius, degree,
colors and all the weights of the magnetic window. -/
theorem trim_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (d : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop, ∀ P : Monomial r, P.Bound ν d C →
      (∫ σ, |P.eval σ - P.trim δ σ|^2 ∂ν.toMeasure) ≤ ε^2 := by
  classical
  obtain ⟨δ,hδ,he⟩ := collision_bound hν hS h 18 d hC hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with r hr P hp
  let f := fun (x : Fin P.degree → ↥(shell r)) i => (x i).val
  have hf : Function.Injective f := fun _ _ hab => funext fun i => Subtype.ext (congrFun hab i)
  have hu : SmallRows ν 18 r P.color (C / Report.unit ν r) δ ε :=
    hr P.degree hp.degree P.color
  change (∫ σ, |(P.eval - P.trim δ) σ|^2 ∂ν.toMeasure) ≤ _
  rw [P.sub_trim]
  refine hu.image f hf (Finset.univ.filter (fun x => ¬Spaced δ x))
    (fun x => ∏ j, P.weight j (x j).val) ?_ ?_ ?_
  · exact fun x _ i => Finset.sdiff_subset (x i).property
  · intro x _
    rw [Finset.abs_prod, ← Fin.prod_const P.degree]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hp.weight i _
  · intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    unfold Spaced at hn
    push Not at hn
    exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
