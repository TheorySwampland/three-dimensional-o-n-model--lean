module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Definition

/-!
# Separating tensor labels and magnetic labels

The finite product and both canonical choices commute with all
reindexings, including changes of the expression for the length.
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

def arrange (A : Fin k → Tensor) (l : Fin m → Fin 2) : Fin (k+m) → Fin 2 ⊕ Tensor :=
  Fin.append (.inr ∘ A) (.inl ∘ l)

theorem order (s : Fin n → Fin 2 ⊕ Tensor) :
    ∃ (k m : ℕ) (e : Fin (k+m) ≃ Fin n) (A : Fin k → Tensor) (l : Fin m → Fin 2),
      s ∘ e = arrange A l := by
  classical
  let P (i : Fin n) := ∃ A, s i = .inr A
  let U := {i : Fin n // P i}
  let V := {i : Fin n // ¬P i}
  let k := Fintype.card U
  let m := Fintype.card V
  let u : Fin k ≃ U := (Fintype.equivFin U).symm
  let v : Fin m ≃ V := (Fintype.equivFin V).symm
  let e : Fin (k+m) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr u v).trans (Equiv.sumCompl P))
  have hu (i : Fin k) : ∃ A, s (u i).val = .inr A := (u i).property
  have hv (i : Fin m) : ∃ c, s (v i).val = .inl c := by
    cases he : s (v i).val with
    | inl c => exact ⟨c,rfl⟩
    | inr A => exact ((v i).property ⟨A,he⟩).elim
  choose A hA using hu
  choose l hl using hv
  refine ⟨k,m,e,A,l,?_⟩
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [arrange,Fin.append_left,Function.comp_apply,← finSumFinEquiv_apply_left]
    change s (((Equiv.sumCongr u v).trans (Equiv.sumCompl P))
      (finSumFinEquiv.symm (finSumFinEquiv (.inl i)))) = _
    rw [Equiv.symm_apply_apply]
    exact hA i
  | right j =>
    rw [arrange,Fin.append_right,Function.comp_apply,← finSumFinEquiv_apply_right]
    change s (((Equiv.sumCongr u v).trans (Equiv.sumCompl P))
      (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))) = _
    rw [Equiv.symm_apply_apply]
    exact hl j

variable (ν z Δ B)

theorem product_reindex (r : ℝ) (j : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (v : Fin n → Site)
    (e : Fin m ≃ Fin n) :
    product ν z Δ B r j (l ∘ e) (v ∘ e) = product ν z Δ B r j l v := by
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => e.prod_comp (fun i => factor z Δ B r j (l i) (v i) σ)

theorem read_reindex (r : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n)
    (e : Fin m ≃ Fin n) :
    read ν z Δ B r m (l ∘ e) (v ∘ e) = read ν z Δ B r n l v := by
  exact congrArg (limUnder atTop)
    (funext fun j => product_reindex ν z Δ B r j l (meshSite j ∘ v) e)

theorem kernel_reindex (l : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n)
    (e : Fin m ≃ Fin n) :
    kernel ν z Δ B m (l ∘ e) (v ∘ e) = kernel ν z Δ B n l v := by
  exact congrArg (limUnder (𝓝[>] (0:ℝ))) (funext fun r => read_reindex ν z Δ B r l v e)

variable {ν z Δ B} {l : Fin n → Fin 2 ⊕ Tensor} {v : Config 2 n}

theorem LatticeLimit.of_reindex (e : Fin m ≃ Fin n)
    (h : LatticeLimit ν z Δ B (l ∘ e) (v ∘ e)) : LatticeLimit ν z Δ B l v := by
  filter_upwards [h] with r hr u hu
  have ht := hr (fun j => u j ∘ e) (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hu (e i))
  simpa only [product_reindex,read_reindex] using ht

theorem WidthLimit.of_reindex (e : Fin m ≃ Fin n)
    (h : WidthLimit ν z Δ B (l ∘ e) (v ∘ e)) : WidthLimit ν z Δ B l v := by
  simpa only [WidthLimit,read_reindex,kernel_reindex] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
