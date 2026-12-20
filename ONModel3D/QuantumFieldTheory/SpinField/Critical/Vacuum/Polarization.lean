module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Density

/-! Reality of finite quadratic forms gives Hermitian symmetry of
all mixed vacuum distributions. The empty word fixes the order of
the conjugate test and its internal labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped ComplexConjugate

variable {d n : ℕ} {Label : Type*} {W : JointDistribution d Label}

theorem WordPositive.conj_pair (hp : WordPositive W) (u v : Word d Label) :
    conj (pairing W v u) = pairing W u v := by
  have hd (w : Word d Label) : (pairing W w w).im = 0 := by
    simpa using (hp 1 (fun _ => w) (fun _ => 1)).1
  have h₁ := (hp 2 ![u,v] ![1,1]).1
  have h₂ := (hp 2 ![u,v] ![1,Complex.I]).1
  simp [Fin.sum_univ_two,hd,Complex.mul_im] at h₁ h₂
  apply Complex.ext <;> simp only [Complex.conj_re,Complex.conj_im] <;> linarith

theorem WordPositive.reverse (hp : WordPositive W) (u : Word d Label) :
    moment W (reverseAdjoint u) = conj (moment W u) := by
  simpa [pairing,reverseAdjoint] using (hp.conj_pair u []).symm

theorem hermitian_of_reverse
    (hr : ∀ u : Word d Label, moment W (reverseAdjoint u) = conj (moment W u)) :
    Hermitian W := by
  intro n l f g hg
  have hgf : g = f.borchersConj := SchwartzMap.ext hg
  subst g
  let s := {x : Test d n | W n (l ∘ Fin.rev) x.borchersConj = conj (W n l x)}
  have hs : IsClosed s := isClosed_eq
    ((W n (l ∘ Fin.rev)).continuous.comp continuous_borchers)
    (Complex.continuous_conj.comp (W n l).continuous)
  refine (hs.closure_subset_iff (s := (tensorSpan d n : Set (Test d n)))).mpr ?_
    (dense_tensorSpan d n f)
  intro x hx
  change x ∈ tensorSpan d n at hx
  change W n (l ∘ Fin.rev) x.borchersConj = conj (W n l x)
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u,rfl⟩ := hy
    have he : (SchwartzMap.productTensor u).borchersConj =
        SchwartzMap.productTensor (reverseTests u) :=
      SchwartzMap.ext fun y => (reverseTests_tensor u y).symm
    rw [he,← moment_make,← moment_make,← reverseAdjoint_make,hr]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [SchwartzMap.borchersConj_add,map_add,h₁,h₂,map_add,map_add]
  | smul c _ _ h => rw [SchwartzMap.borchersConj_smul,map_smul,h,map_smul,smul_eq_mul,
      smul_eq_mul,map_mul]

theorem WordPositive.hermitian (hp : WordPositive W) : Hermitian W :=
  hermitian_of_reverse hp.reverse

theorem ProductPositive.hermitian (hp : ProductPositive W) : Hermitian W :=
  hp.words.hermitian

theorem hermitian_of_joint (hp : JointPositiveDefinite W) : Hermitian W :=
  (ProductPositive.of_joint hp).hermitian

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
