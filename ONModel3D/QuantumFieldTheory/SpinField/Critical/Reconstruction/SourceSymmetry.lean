module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.SourcePairing
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Polarization

/-! The two nonempty source blocks may be exchanged by Hermitian
symmetry of the common OS matrix. Density of the compact sources is
independent of the component list, so the same identity holds on
arbitrary Schwartz blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open OSReconstruction QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped ComplexConjugate

variable {N : ℕ+} {M : MomentFamily N} {D : Reduced N} {n m : ℕ}

def sourceWord (l : Fin n → Fin N) (f : Source n) : HalfWord N (orderedPositiveTimeRegion 2) :=
  ⟨n,l,f.f,f.ordered⟩

theorem source_reflected (f : Source n) (g : Source m) :
    reflectedTensor timeMirror f.f g.f = f.f.osConjTensorProduct g.f := by
  apply SchwartzMap.ext
  intro x
  rw [reflectedTensor_spec timeMirror _ _ x,SchwartzNPoint.osConjTensorProduct,
    SchwartzMap.tensorProduct_apply,SchwartzNPoint.osConj_apply]
  simp only [timeMirror_apply]
  rfl

theorem source_inner (M : MomentFamily N) (l : Fin n → Fin N) (b : Fin m → Fin N)
    (f : Source n) (g : Source m) :
    innerWord M timeMirror (sourceWord l f) (sourceWord b g) =
      M (n+m) (Fin.append l b) (f.f.osConjTensorProduct g.f) := by
  rw [← source_reflected]
  rfl

theorem source_conj (hos : IsOSMultiplet M) (l : Fin n → Fin N) (b : Fin m → Fin N)
    (f : Source n) (g : Source m) :
    conj (M (m+n) (Fin.append b l) (g.f.osConjTensorProduct f.f)) =
      M (n+m) (Fin.append l b) (f.f.osConjTensorProduct g.f) := by
  rw [← source_inner,← source_inner]
  exact (time_positive hos.positive).inner_conj _ _

theorem OrderedRecovery.block_conj (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (l : Fin n → Fin N) (b : Fin m → Fin N) (hn : 0 < n) (hm : 0 < m)
    (φ : Test 2 n) (ψ : Test 2 m) :
    conj (Vacuum.blockPair D.full b l ψ φ) = Vacuum.blockPair D.full l b φ ψ := by
  cases n with
  | zero => exact False.elim (by omega)
  | succ n =>
    cases m with
    | zero => exact False.elim (by omega)
    | succ m =>
      let s := {p : Test 2 (n+1) × Test 2 (m+1) |
        conj (Vacuum.blockPair D.full b l p.2 p.1) = Vacuum.blockPair D.full l b p.1 p.2}
      have hc : IsClosed s := isClosed_eq
        (Complex.continuous_conj.comp
          ((Vacuum.continuous_blockPair D.full b l).comp continuous_swap))
        (Vacuum.continuous_blockPair D.full l b)
      refine hc.closure_subset_iff.mpr ?_ (((matches_dense _).prod (matches_dense _)) (φ,ψ))
      rintro ⟨x,y⟩ ⟨⟨f,hf⟩,⟨g,hg⟩⟩
      change conj (D.full _ _ (y.conjTensorProduct x)) = D.full _ _ (x.conjTensorProduct y)
      rw [he.source_right hos b l hg hf,he.source_right hos l b hf hg]
      exact source_conj hos l b f g

theorem OrderedRecovery.word_conj (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (u v : Vacuum.Word 2 (Fin N)) (hu : 0 < u.length) (hv : 0 < v.length) :
    conj (Vacuum.pairing D.full v u) = Vacuum.pairing D.full u v := by
  have h := he.block_conj hos (Vacuum.labels u) (Vacuum.labels v) hu hv
    (SchwartzMap.productTensor (Vacuum.tests u)) (SchwartzMap.productTensor (Vacuum.tests v))
  simpa only [Vacuum.blockPair_products,Vacuum.make_labels_tests] using h

theorem OrderedRecovery.reverse (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (h1 : ∀ l, D.full 1 l = 0) (u : Vacuum.Word 2 (Fin N)) :
    Vacuum.moment D.full (Vacuum.reverseAdjoint u) = conj (Vacuum.moment D.full u) := by
  cases u with
  | nil =>
    rw [show Vacuum.reverseAdjoint (d := 2) (Label := Fin N) [] = [] from rfl]
    change D.full 0 _ _ = conj (D.full 0 _ _)
    simp [normalized,SchwartzMap.productTensor_apply]
  | cons a u =>
    cases u with
    | nil =>
      rw [show Vacuum.reverseAdjoint [a] = [Vacuum.adjointLetter a] from rfl]
      change D.full 1 _ _ = conj (D.full 1 _ _)
      rw [h1,h1]
      simp
    | cons b v =>
      have h := he.word_conj hos (b::v) (Vacuum.reverseAdjoint [a]) (by simp) (by simp [Vacuum.reverseAdjoint])
      rw [Vacuum.pairing,Vacuum.pairing,Vacuum.reverseAdjoint_reverseAdjoint] at h
      change Vacuum.moment D.full (Vacuum.reverseAdjoint ([a] ++ b::v)) = _
      rw [Vacuum.reverseAdjoint_append]
      exact h.symm

theorem OrderedRecovery.hermitian (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (h1 : ∀ l, D.full 1 l = 0) : Vacuum.Hermitian D.full :=
  Vacuum.hermitian_of_reverse (he.reverse hos h1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end
