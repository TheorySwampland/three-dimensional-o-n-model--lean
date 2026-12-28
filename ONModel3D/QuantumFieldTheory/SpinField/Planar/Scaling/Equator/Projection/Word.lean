module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
public import UniqueCFT.Geometry.Wedge.Conjugate

/-!
# From one magnetic insertion to an ordered word

Test the next insertion against a bounded commutant orbit. Its density
gives equality of the vectors after each step without assuming that
the unitary preserves the unbounded field domain.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant mem_conjugate)
open Critical.Rotation (productTest productTest_apply)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {D : Set (Point 2)} {n : ℕ}
    {W : JointDistribution 2 (Fin 2)}

/-- Keep the domain witness on each partial word. -/
def product (J : JointField 2 E (Fin 2)) (l : Fin n → Fin 2) (f : Fin n → RealTest) : J.domain :=
  J.word (List.ofFn fun i => (l i, JointField.complexify (f i))) J.vacuum

theorem product_cons (l : Fin (n+1) → Fin 2) (f : Fin (n+1) → RealTest) :
    product J l f = field J (l 0) (f 0) (product J (l ∘ Fin.succ) (f ∘ Fin.succ)) := by
  simp only [product, JointField.word, List.ofFn_succ, List.map_cons, List.prod_cons]
  rfl

theorem vacuum_product (hw : J.Represents W) (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    W n l (productTest f) = ⟪J.vacuum.val, (product J l f).val⟫_ℂ := by
  apply hw n l (JointField.complexify ∘ f)
  intro x
  rw [productTest_apply, Complex.ofReal_prod]
  rfl

variable [CompleteSpace E] {M : VonNeumannAlgebra E} {V : Motion E}

theorem Pulses.insert (h : Pulses J M D) (hc : Cyclic M.commutant J.vacuum.val)
    (hV : conjugate V M = M) (hΩ : V J.vacuum.val = J.vacuum.val)
    {a : Fin 2} {f g : RealTest} (hf : Inside D f) (hg : Inside D g)
    (h₁ : V (leg J a f) = leg J a g) {ξ η : J.domain} (hξη : V ξ.val = η.val) :
    V (field J a f ξ).val = (field J a g η).val := by
  apply ext_inner_left ℂ
  intro x
  refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)) (hc x)
  rintro _ ⟨⟨Q, hQ⟩, rfl⟩
  have hp : V.conjStarAlgEquiv.symm Q ∈ M.commutant := by
    rw [← mem_conjugate, ← conjugate_commutant, hV]
    exact hQ
  have he := h.move a hf hp ξ
  change ⟪V.symm (Q (V J.vacuum.val)), (field J a f ξ).val⟫_ℂ =
    ⟪V.symm (Q (V (leg J a f))), ξ.val⟫_ℂ at he
  rw [hΩ, h₁, ← V.inner_map_map (V.symm _) _, V.apply_symm_apply,
    ← V.inner_map_map (V.symm _) _, V.apply_symm_apply, hξη] at he
  exact he.trans (h.move a hg hQ η).symm

/-- Each factor need only have the correct image on the vacuum. -/
theorem Pulses.transport (h : Pulses J M D) (hc : Cyclic M.commutant J.vacuum.val)
    (hV : conjugate V M = M) (hΩ : V J.vacuum.val = J.vacuum.val)
    (l : Fin n → Fin 2) (f g : Fin n → RealTest)
    (hf : ∀ i, Inside D (f i)) (hg : ∀ i, Inside D (g i))
    (h₁ : ∀ i, V (leg J (l i) (f i)) = leg J (l i) (g i)) :
    V (product J l f).val = (product J l g).val := by
  induction n with
  | zero =>
    simpa only [product, JointField.word, List.ofFn_zero, List.map_nil, List.prod_nil,
      one_apply_eq_self] using hΩ
  | succ n ih =>
    rw [product_cons, product_cons l g]
    exact h.insert hc hV hΩ (hf 0) (hg 0) (h₁ 0)
      (ih (l ∘ Fin.succ) (f ∘ Fin.succ) (g ∘ Fin.succ)
        (fun i => hf _) (fun i => hg _) (fun i => h₁ _))

theorem Pulses.invariant (h : Pulses J M D) (hc : Cyclic M.commutant J.vacuum.val)
    (hV : conjugate V M = M) (hΩ : V J.vacuum.val = J.vacuum.val)
    (hw : J.Represents W) (l : Fin n → Fin 2) (f g : Fin n → RealTest)
    (hf : ∀ i, Inside D (f i)) (hg : ∀ i, Inside D (g i))
    (h₁ : ∀ i, V (leg J (l i) (f i)) = leg J (l i) (g i)) :
    W n l (productTest g) = W n l (productTest f) := by
  rw [vacuum_product hw, vacuum_product hw, ← V.inner_map_map J.vacuum.val
    (product J l f).val, hΩ, h.transport hc hV hΩ l f g hf hg h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
