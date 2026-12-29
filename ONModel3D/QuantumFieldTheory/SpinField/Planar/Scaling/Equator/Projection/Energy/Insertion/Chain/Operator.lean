module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Chain.First
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The same bounded insertion acts on all initial words.
Extending by zero on their orthogonal complement preserves
the bound and leaves the prescribed vectors unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Filter Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ι : Type*} {v : ℕ → ι → E} {R : ℝ}

omit [CompleteSpace E] in
private theorem finite (hR : 0 < R)
    (hs : ∀ n i j, ⟪v (n+1) i,v (n+1) j⟫_ℂ = ⟪v n i,v (n+2) j⟫_ℂ)
    (hb : ∀ i, ∃ D : ℝ, ∀ n, ‖v n i‖ ≤ D * R^n)
    (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (v 1) c‖ ≤ R * ‖Finsupp.linearCombination ℂ (v 0) c‖ := by
  choose D hD using hb
  let x (n : ℕ) := Finsupp.linearCombination ℂ (v n) c
  refine first_bound (x := x) (D := ∑ i ∈ c.support, ‖c i‖ * D i) hR ?_ ?_
  · intro n
    simp only [x,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,hs]
  intro n
  rw [Finset.sum_mul]
  refine (norm_sum_le c.support (fun i => c i • v n i)).trans ?_
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD i n) (norm_nonneg _)

theorem insertion (hR : 0 < R)
    (hs : ∀ n i j, ⟪v (n+1) i,v (n+1) j⟫_ℂ = ⟪v n i,v (n+2) j⟫_ℂ)
    (hb : ∀ i, ∃ D : ℝ, ∀ n, ‖v n i‖ ≤ D * R^n) :
    ∃ A : E →L[ℂ] E, ‖A‖ ≤ R ∧ ∀ i, A (v 0 i) = v 1 i := by
  let g := Finsupp.linearCombination ℂ (v 0)
  let f := Finsupp.linearCombination ℂ (v 1)
  let S := (LinearMap.range g).topologicalClosure
  let e := g.codRestrict S fun c => (LinearMap.range g).le_topologicalClosure
    (LinearMap.mem_range_self g c)
  have hd : DenseRange e := by
    apply Metric.denseRange_iff.mpr
    intro x ε hε
    have hx : x.val ∈ closure (Set.range g) := x.property
    obtain ⟨_,⟨c,rfl⟩,hc⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact ⟨c,hc⟩
  have hfn (c) : ‖f c‖ ≤ R * ‖e c‖ := finite hR hs hb c
  let A := (f.extendOfNorm e).comp S.orthogonalProjectionOnto
  refine ⟨A,?_,?_⟩
  · apply A.opNorm_le_bound hR.le
    intro x
    exact (LinearMap.norm_extendOfNorm_apply_le hd R hfn _).trans
      (mul_le_mul_of_nonneg_left (S.norm_orthogonalProjectionOnto_apply_le _) hR.le)
  · intro i
    have he (c) : A (g c) = f c := by
      change f.extendOfNorm e (S.orthogonalProjectionOnto (e c).val) = _
      rw [S.orthogonalProjectionOnto_mem_subspace_eq_self]
      exact LinearMap.extendOfNorm_eq hd ⟨R,hfn⟩ _
    simpa [g,f,Finsupp.linearCombination_single] using he (Finsupp.single i 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
