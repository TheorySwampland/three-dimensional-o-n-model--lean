module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Insertion

/-! The same algebraic word domain is invariant under every component.
For fixed input in this domain the resulting vector is continuous in
the complex Schwartz test by the diagonal Gram formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

variable {d : ℕ} {Label : Type*} (W : JointDistribution d Label)
  (hh : Hermitian W) (hp : JointPositiveDefinite W)

def insertLetter (a : JointField.Letter d Label) : Module.End ℂ (wordGram W hh hp).domain :=
  (wordGram W hh hp).action (List.cons a)

@[simp] theorem insertLetter_ket (a : JointField.Letter d Label) (u : Word d Label) :
    insertLetter W hh hp a ((wordGram W hh hp).ket u) = (wordGram W hh hp).ket (a :: u) :=
  (wordGram W hh hp).action_ket (p := List.cons a) (q := List.cons (adjointLetter a)) (pairing_cons W a) u

theorem insertLetter_adjoint (a : JointField.Letter d Label) (x y : (wordGram W hh hp).domain) :
    ⟪(insertLetter W hh hp a x).val,y.val⟫_ℂ =
      ⟪x.val,(insertLetter W hh hp (adjointLetter a) y).val⟫_ℂ :=
  (wordGram W hh hp).action_adjoint (p := List.cons a) (q := List.cons (adjointLetter a)) (pairing_cons W a) x y

def act (a : Label) : Window d →ₗ[ℂ] Module.End ℂ (wordGram W hh hp).domain where
  toFun f := insertLetter W hh hp (a,f)
  map_add' f g := by
    apply (wordGram W hh hp).end_ext
    intro u
    rw [LinearMap.add_apply,insertLetter_ket,insertLetter_ket,insertLetter_ket]
    apply Subtype.ext
    rw [Submodule.coe_add,Gram.ket_val,Gram.ket_val,Gram.ket_val]
    apply (wordGram W hh hp).eq_of_vector_inner
    intro v
    rw [inner_add_right,Gram.inner_vector,Gram.inner_vector,Gram.inner_vector]
    exact pairing_prepend_add W a v u f g
  map_smul' c f := by
    apply (wordGram W hh hp).end_ext
    intro u
    rw [LinearMap.smul_apply,insertLetter_ket,insertLetter_ket,RingHom.id_apply]
    apply Subtype.ext
    rw [Submodule.coe_smul,Gram.ket_val,Gram.ket_val]
    apply (wordGram W hh hp).eq_of_vector_inner
    intro v
    rw [inner_smul_right,Gram.inner_vector,Gram.inner_vector]
    exact pairing_prepend_smul W a v u c f

@[simp] theorem act_ket (a : Label) (f : Window d) (u : Word d Label) :
    act W hh hp a f ((wordGram W hh hp).ket u) = (wordGram W hh hp).ket ((a,f) :: u) :=
  insertLetter_ket W hh hp _ _

def inserted (a : Label) (u : Word d Label) : Window d →ₗ[ℂ] (wordGram W hh hp).Space :=
  (wordGram W hh hp).domain.subtype.comp ((act W hh hp a).flip ((wordGram W hh hp).ket u))

@[simp] theorem inserted_apply (a : Label) (u : Word d Label) (f : Window d) :
    inserted W hh hp a u f = (wordGram W hh hp).vector ((a,f) :: u) := by
  change (act W hh hp a f ((wordGram W hh hp).ket u)).val = _
  rw [act_ket,Gram.ket_val]

theorem continuous_inserted (a : Label) (u : Word d Label) :
    Continuous (inserted W hh hp a u) := by
  let T := inserted W hh hp a u
  have h : Continuous (fun f : Window d => ‖T f‖) := by
    simp only [T,inserted_apply,norm_eq_sqrt_re_inner (𝕜 := ℂ),Gram.inner_vector]
    exact (Complex.continuous_re.comp (continuous_pairing_prepend W a u)).sqrt
  apply continuous_iff_continuousAt.mpr
  intro f
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (h.comp (continuous_id.sub (continuous_const (y := f)))).tendsto f
  simpa only [T,Function.comp_def,Pi.sub_apply,id_eq,sub_self,map_zero,norm_zero,map_sub] using ht

theorem continuous_act (a : Label) (x : (wordGram W hh hp).domain) :
    Continuous fun f => (act W hh hp a f x).val := by
  induction x using (wordGram W hh hp).domain_induction with
  | h0 => simp only [map_zero,Submodule.coe_zero]; exact continuous_const
  | ha x y hx hy =>
    simp only [map_add,Submodule.coe_add]
    exact hx.add hy
  | hs c u =>
    simp only [map_smul,Submodule.coe_smul,act_ket,Gram.ket_val]
    have h := continuous_inserted W hh hp a u
    simp only [show ⇑(inserted W hh hp a u) = _ from funext (inserted_apply W hh hp a u)] at h
    exact h.const_smul c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
