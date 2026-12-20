module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.SourceSymmetry

/-! Vacuum faces of the mixed source identity. The nonempty right
block paired with an empty left block gives each individual source
factor. In particular the original Euclidean centering supplies the
one-letter case of Hermitian symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open OSReconstruction QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom
open scoped ComplexConjugate

variable {N : ℕ+} {M : MomentFamily N} {D : Reduced N} {n m : ℕ}

theorem entry_cast (W : JointDistribution 2 (Fin N)) (h : m = n)
    (l : Fin n → Fin N) (b : Fin m → Fin N) (f : Test 2 n) (g : Test 2 m)
    (hl : ∀ i, b (Fin.cast h.symm i) = l i)
    (hg : ∀ x, g x = f (fun i => x (Fin.cast h.symm i))) :
    W m b g = W n l f := by
  subst m
  have hb : b = l := funext hl
  have he : g = f := SchwartzMap.ext hg
  rw [hb,he]

theorem entry_empty_left (W : JointDistribution 2 (Fin N)) (l : Fin n → Fin N)
    (e : Fin 0 → Fin N) (f : Test 2 n) (g : Test 2 (0+n))
    (hg : ∀ x, g x = f (splitLast 0 n x)) :
    W (0+n) (Fin.append e l) g = W n l f := by
  apply entry_cast W (Nat.zero_add n)
  · intro i
    have he : Fin.cast (Nat.zero_add n).symm i = Fin.natAdd 0 i := by
      ext
      simp
    rw [he,Fin.append_right]
  · intro x
    rw [hg]
    apply congrArg f
    funext i
    exact congrArg x (Fin.ext (by simp))

theorem Matches.empty {φ : Test 2 0} {f : Source 0} (hφ : Matches φ f) : φ 0 = f.f 0 :=
  section43TransformComponent_zero_eval_eq 2 φ f.f f.ordered f.compact hφ

theorem OrderedRecovery.factor (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (l : Fin n → Fin N) {φ : Test 2 n} {f : Source n} (hφ : Matches φ f) :
    D.full n l φ = M n l f.f := by
  cases n with
  | zero => rw [D.normalized,hos.normalized,hφ.empty]
  | succ n =>
    let u : Source 0 := ⟨SchwartzMap.productTensor (fun _ : Fin 0 => 0),
      by intro x _ i; exact Fin.elim0 i, HasCompactSupport.of_compactSpace _⟩
    have hu (x : Config 2 0) : u.f x = 1 := by simp [u,SchwartzMap.productTensor_apply]
    let ψ := section43TransformComponentTarget 2 0 u.f u.ordered u.compact
    have hψ : Matches ψ u :=
      section43TransformComponentTarget_freq_eq 2 0 u.f u.ordered u.compact
    have hψ' (x : Config 2 0) : ψ x = 1 :=
      (congrArg ψ (Subsingleton.elim x 0)).trans (hψ.empty.trans (hu _))
    let e : Fin 0 → Fin N := Fin.elim0
    have h := he.source_right hos e l hψ hφ
    refine Eq.trans (entry_empty_left D.full l (e ∘ Fin.rev) φ (ψ.conjTensorProduct φ) ?_).symm
      (h.trans (entry_empty_left M l e f.f (u.f.osConjTensorProduct f.f) ?_))
    · intro x
      rw [SchwartzMap.conjTensorProduct_apply,hψ',map_one,one_mul]
    · intro x
      rw [SchwartzNPoint.osConjTensorProduct,SchwartzMap.tensorProduct_apply,
        SchwartzNPoint.osConj_apply,hu,map_one,one_mul]

theorem OrderedRecovery.one_zero (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (h1 : ∀ l, M 1 l = 0) (l : Fin 1 → Fin N) : D.full 1 l = 0 := by
  apply ContinuousLinearMap.ext
  intro φ
  refine (matches_dense 1).induction (P := fun f => D.full 1 l f = 0) ?_
    (isClosed_eq (D.full 1 l).continuous continuous_const) φ
  rintro x ⟨f,hf⟩
  rw [he.factor hos l hf,h1]
  rfl

theorem append_empty (l : Fin n → Fin N) (e : Fin 0 → Fin N) :
    Fin.append l e = l := by
  funext j
  exact Fin.append_left l e j

theorem OrderedRecovery.source_empty (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (hh : Vacuum.Hermitian D.full) (l : Fin n → Fin N) (b : Fin 0 → Fin N)
    {φ : Test 2 n} {ψ : Test 2 0} {f : Source n} {g : Source 0}
    (hφ : Matches φ f) (hψ : Matches ψ g) :
    D.full (n+0) (Fin.append (l ∘ Fin.rev) b) (φ.conjTensorProduct ψ) =
      M (n+0) (Fin.append l b) (f.f.osConjTensorProduct g.f) := by
  have hB : φ.conjTensorProduct ψ = ψ 0 • φ.borchersConj := by
    ext x
    rw [SchwartzMap.conjTensorProduct_apply,smul_apply,
      SchwartzMap.borchersConj_apply,smul_eq_mul,mul_comm,
      show splitLast n 0 x = 0 from Subsingleton.elim _ _]
    rfl
  have hE : f.f.osConjTensorProduct g.f = g.f 0 • f.f.osConj := by
    ext x
    rw [SchwartzNPoint.osConjTensorProduct,SchwartzMap.tensorProduct_apply,
      smul_apply,smul_eq_mul,mul_comm,
      show splitLast n 0 x = 0 from Subsingleton.elim _ _]
    rfl
  rw [append_empty,append_empty,hB,hE,hψ.empty,map_smul,map_smul]
  change g.f 0 • D.full n (l ∘ Fin.rev) φ.borchersConj = g.f 0 • M n l f.f.osConj
  rw [hh n l φ φ.borchersConj (SchwartzMap.borchersConj_apply φ),he.factor hos l hφ,
    hos.reality n l f.f f.f.osConj (SchwartzNPoint.osConj_apply f.f)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end
