module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Span
import OSReconstruction.Wightman.Reconstruction.DenseCLM
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceClosure

/-! Passing from the algebraic tensor span to joint Wightman positivity.
One product topology is used for the whole family of labelled tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.WightmanAxiom

variable {d n m : ℕ} {Label : Type*} {W : JointDistribution d Label}

theorem dense_tensorSpan (d n : ℕ) : Dense (tensorSpan d n : Set (Test d n)) :=
  productTensor_span_dense d n

theorem continuous_borchers : Continuous (fun f : Test d n => f.borchersConj) :=
  OSReconstruction.borchersConj_continuous_closure

theorem continuous_blockPair (W : JointDistribution d Label) (l : Fin n → Label) (b : Fin m → Label) :
    Continuous (fun p : Test d n × Test d m => blockPair W l b p.1 p.2) :=
  (W (n+m) (Fin.append (l ∘ Fin.rev) b)).continuous.comp
    OSReconstruction.conjTensorProduct_continuous_closure

/-- All cross terms converge together, also between different degrees. -/
theorem joint_of_dense (s : (n : ℕ) → Set (Test d n)) (hd : ∀ n, Dense (s n))
    (hp : ∀ (k : ℕ) (n : Fin k → ℕ) (l : (i : Fin k) → Fin (n i) → Label)
      (f : (i : Fin k) → Test d (n i)), (∀ i, f i ∈ s (n i)) →
      let q := ∑ i, ∑ j, blockPair W (l i) (l j) (f i) (f j)
      q.im = 0 ∧ 0 ≤ q.re) : JointPositiveDefinite W := by
  intro k n l f h ht
  have hh : h = fun i j => (f i).conjTensorProduct (f j) :=
    funext fun i => funext fun j => SchwartzMap.ext (ht i j)
  subst h
  let E := (i : Fin k) → Test d (n i)
  let q (g : E) := ∑ i, ∑ j, blockPair W (l i) (l j) (g i) (g j)
  have hc : Continuous q := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    have ha (t : Fin k) : Continuous (fun g : E => g t) :=
      continuous_apply (A := fun r => Test d (n r)) t
    exact (continuous_blockPair W (l i) (l j)).comp ((ha i).prodMk (ha j))
  have hclosed : IsClosed {g : E | (q g).im = 0 ∧ 0 ≤ (q g).re} :=
    (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hc))
  let A : Set E := Set.pi Set.univ (fun i => s (n i))
  have ha : Dense A := dense_pi Set.univ (fun i _ => hd (n i))
  exact (hclosed.closure_subset_iff (s := A)).mpr
    (fun g hg => hp k n l g (fun i => hg i (Set.mem_univ i))) (ha f)

theorem WordPositive.joint (hp : WordPositive W) : JointPositiveDefinite W :=
  joint_of_dense (fun n => tensorSpan d n) (dense_tensorSpan d) hp.on_span

theorem ProductPositive.joint (hp : ProductPositive W) : JointPositiveDefinite W :=
  hp.words.joint

theorem productPositive_iff : ProductPositive W ↔ JointPositiveDefinite W :=
  ⟨ProductPositive.joint,ProductPositive.of_joint⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
