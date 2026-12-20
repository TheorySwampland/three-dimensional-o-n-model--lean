module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.JointPositive
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Cluster
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVINativeClustering

/-! Spatial translation preserves the Fourier–Laplace correspondence.
Cluster the two Euclidean sources on the selected word, then use the
common positive matrix to extend uniformly to both Schwartz blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open OSReconstruction QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom

variable {N : ℕ+} {M : MomentFamily N} {D : Reduced N} {n m : ℕ}

theorem Matches.spatial {ψ : Test 2 m} {g : Source m} (hψ : Matches ψ g)
    (a : Point 2) (ha : a 0 = 0) :
    ∃ g' : Source m, Matches (translateSchwartzNPoint a ψ) g' ∧
      g'.f = translateSchwartzNPoint a g.f := by
  cases m with
  | zero =>
    have e (f : Test 2 0) : translateSchwartzNPoint a f = f :=
      SchwartzMap.ext fun x => (translateSchwartzNPoint_apply a f x).trans
        (congrArg f (Subsingleton.elim _ _))
    exact ⟨g,(e ψ).symm ▸ hψ,(e g.f).symm⟩
  | succ m =>
    let v := fun i : Fin 2 => a i.succ
    have he : Fin.cons 0 v = a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [v,ha]
    have h0 : (Fin.cons 0 v : Point 2) 0 = 0 := by simp
    have ho := translateSchwartzNPoint_preserves_ordered_positive_tsupport_spatial
      (Fin.cons 0 v : Point 2) h0 g.f g.ordered
    have hc := translateSchwartzNPoint_hasCompactSupport (Fin.cons 0 v : Point 2) g.f g.compact
    rw [← he]
    exact ⟨⟨_,ho,hc⟩,section43FrequencyProjection_translate_spatial_of_transformComponent
      (m+1) (Nat.succ_pos _) v ψ g.f g.ordered g.compact ho hc hψ,rfl⟩

theorem OrderedRecovery.cluster_source (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (hh : Vacuum.Hermitian D.full) (l : Fin n → Fin N) (b : Fin m → Fin N)
    {φ : Test 2 n} {ψ : Test 2 m} {f : Source n} {g : Source m}
    (hφ : Matches φ f) (hψ : Matches ψ g) :
    Vacuum.ClusterAt D.full l b φ.borchersConj ψ := by
  have hr : l ∘ Fin.rev ∘ Fin.rev = l := by funext i; simp
  have hl : D.full n l φ.borchersConj = M n (l ∘ Fin.rev) f.f.osConj := by
    have h := hh n (l ∘ Fin.rev) φ _ (SchwartzMap.borchersConj_apply φ)
    rw [Function.comp_assoc,hr,he.factor hos _ hφ] at h
    exact h.trans (hos.reality n _ _ _ (SchwartzNPoint.osConj_apply f.f)).symm
  intro ε hε
  obtain ⟨r,hr0,hc⟩ := hos.cluster n m (l ∘ Fin.rev) b f.f.osConj g.f ε hε
  refine ⟨r,hr0,?_⟩
  intro a ha hlarge t ht
  obtain ⟨u,hu,eu⟩ := hψ.spatial a ha
  have heq : t = φ.conjTensorProduct (translateSchwartzNPoint a ψ) := by
    ext x
    rw [ht,SchwartzMap.conjTensorProduct,SchwartzMap.tensorProduct_apply,
      translateSchwartzNPoint_apply]
    rfl
  have hp := he.pairing hos hh (l ∘ Fin.rev) b hφ hu
  rw [Vacuum.blockPair,Function.comp_assoc,hr,eu] at hp
  rw [heq,hp,hl,he.factor hos b hψ]
  apply hc a ha hlarge
  intro x
  rw [SchwartzNPoint.osConjTensorProduct,SchwartzMap.tensorProduct_apply,
    translateSchwartzNPoint_apply]
  rfl

theorem OrderedRecovery.cluster (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (h1 : ∀ l, M 1 l = 0) : Vacuum.Cluster D.full := by
  let s (k : ℕ) := {f : Test 2 k | ∃ u, Matches f u}
  let t (k : ℕ) := (fun f : Test 2 k => f.borchersConj) '' s k
  have ht (k : ℕ) : Dense (t k) := by
    have hi : Function.Involutive (fun f : Test 2 k => f.borchersConj) :=
      SchwartzMap.borchersConj_borchersConj
    exact hi.surjective.denseRange.dense_image Vacuum.continuous_borchers (matches_dense k)
  apply Vacuum.cluster_of_dense t s ht matches_dense (he.positive hos h1) D.translation
  rintro n m l b _ ψ ⟨φ,⟨f,hf⟩,rfl⟩ ⟨g,hg⟩
  exact he.cluster_source hos (he.hermitian hos (he.one_zero hos h1)) l b hf hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end
