module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Exchange

/-! Joint Wightman reconstruction on the cyclic polynomial domain.
A single positive form supplies every field, every mixed word, and
the vacuum. The construction also covers degenerate two-point data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {d : ℕ} {Label : Type*} (W : JointDistribution d Label)
  (hh : Hermitian W) (hp : JointPositiveDefinite W)

/-- All component operators act by left insertion on one cyclic domain. -/
def field : JointField d (wordGram W hh hp).Space Label where
  domain := (wordGram W hh hp).domain
  vacuum := (wordGram W hh hp).ket []
  act := act W hh hp
  adjoint := id

theorem field_word (u : Word d Label) :
    (field W hh hp).word u (field W hh hp).vacuum = (wordGram W hh hp).ket u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change ((field W hh hp).act a.1 a.2 * (field W hh hp).word u) _ = _
    rw [mul_apply_eq_comp,ih]
    exact act_ket W hh hp a.1 a.2 u

theorem field_vector (u : Word d Label) :
    (field W hh hp).vector u = (wordGram W hh hp).vector u :=
  congrArg Subtype.val (field_word W hh hp u)

theorem field_vacuum_pair (u : Word d Label) :
    ⟪(field W hh hp).vacuum.val,(field W hh hp).vector u⟫_ℂ = moment W u := by
  rw [field_vector]
  exact (wordGram W hh hp).inner_vector [] u

theorem field_unit (hn : ∀ (l : Fin 0 → Label) (f : Test d 0), W 0 l f = f 0) :
    ‖(field W hh hp).vacuum.val‖ = 1 := by
  have h : ⟪(field W hh hp).vacuum.val,(field W hh hp).vacuum.val⟫_ℂ = 1 := by
    rw [show ⟪(field W hh hp).vacuum.val,(field W hh hp).vacuum.val⟫_ℂ = moment W []
      from field_vacuum_pair W hh hp []]
    change W 0 _ (SchwartzMap.productTensor (tests ([] : Word d Label))) = 1
    rw [hn,SchwartzMap.productTensor_apply]
    simp
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),h]
  simp

theorem field_cyclic :
    Dense (Submodule.span ℂ (Set.range (field W hh hp).vector) :
      Set (wordGram W hh hp).Space) := by
  rw [funext (field_vector W hh hp),(wordGram W hh hp).span_vector]
  exact (wordGram W hh hp).dense_domain

theorem field_regular (hn : ∀ (l : Fin 0 → Label) (f : Test d 0), W 0 l f = f 0) :
    (field W hh hp).IsRegular where
  unit := field_unit W hh hp hn
  dense := (wordGram W hh hp).dense_domain
  cyclic := field_cyclic W hh hp
  involutive _ := rfl
  continuous := continuous_act W hh hp
  adjoint a f x y := insertLetter_adjoint W hh hp (a,f) x y

theorem field_represents : (field W hh hp).Represents W := by
  intro n l f g hg
  have he : g = SchwartzMap.productTensor f :=
    SchwartzMap.ext fun x => (hg x).trans (SchwartzMap.productTensor_apply f x).symm
  change W n l g = ⟪(field W hh hp).vacuum.val,(field W hh hp).vector (make l f)⟫_ℂ
  rw [field_vacuum_pair,moment_make,he]

theorem field_local (hl : Locality W) : (field W hh hp).IsLocal := by
  intro a b f g hs x
  have hc : act W hh hp a f * act W hh hp b g = act W hh hp b g * act W hh hp a f := by
    apply (wordGram W hh hp).end_ext
    intro u
    simp only [mul_apply_eq_comp,act_ket]
    apply Subtype.ext
    apply (wordGram W hh hp).eq_of_vector_inner
    intro v
    rw [Gram.ket_val,Gram.ket_val,Gram.inner_vector,Gram.inner_vector]
    exact hl.exchange a b f g hs (reverseAdjoint v) u
  exact DFunLike.congr_fun hc x

/-- The normalized Hermitian positive local multiplet has a common
vacuum representation. No spectral or nondegeneracy assumption enters
this part of reconstruction. -/
theorem hasCommonVacuum {Label : Type} {W : JointDistribution d Label}
    (hn : ∀ (l : Fin 0 → Label) (f : Test d 0), W 0 l f = f 0)
    (hh : ∀ (n : ℕ) (l : Fin n → Label) (f g : Test d n),
      (∀ x, g x = starRingEnd ℂ (f (x ∘ Fin.rev))) →
      W n (l ∘ Fin.rev) g = starRingEnd ℂ (W n l f))
    (hp : JointPositiveDefinite W)
    (hl : ∀ (n : ℕ) (l : Fin n → Label) (i : Fin n) (hi : i.val + 1 < n)
      (f g : Test d n),
      let j : Fin n := ⟨i.val + 1, hi⟩
      (∀ x, f x ≠ 0 → Spacelike (x i - x j)) →
      (∀ x, g x = f (x ∘ Equiv.swap i j)) → W n l f = W n (l ∘ Equiv.swap i j) g) :
    HasCommonVacuum W :=
  ⟨(wordGram W hh hp).Space,inferInstance,inferInstance,inferInstance,field W hh hp,
    field_regular W hh hp hn,fun _ => rfl,field_local W hh hp hl,field_represents W hh hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
