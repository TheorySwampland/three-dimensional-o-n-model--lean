module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Ultra.Span
public import UniqueCFT.Entropy.Contact.Triple

/-! Each product-state variational test needs only the actions of
finitely many operators and their adjoints. All three scalar readings
of the test then converge along the physical ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Equator.Loop.Time.Light
open UniqueCFT.Entropy.Kosaki (trialData)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}
    {D : ∀ i, VonNeumannAlgebra (E i)}

variable {B : VonNeumannAlgebra H} {F : ∀ i, VonNeumannAlgebra (E i)}
    {Ω : H} {X : Ultra.sections E}

def adjointFamily (Y : Ultra.operators E) : Ultra.operators E :=
  ⟨fun i => star (Y.val i),by
    obtain ⟨C,hC⟩ := Y.property
    exact ⟨C,fun i => (norm_star _).trans_le (hC i)⟩⟩

theorem adjoint_action (U : Ultrafilter ι) (Y : Ultra.operators E) :
    Ultra.operator U (adjointFamily Y) = star (Ultra.operator U Y) :=
  Ultra.operator_adjoint U (.of_forall fun _ => rfl)

omit [CompleteSpace H] [∀ i, CompleteSpace (E i)] in
theorem inner_limit {Y : Ultra.sections E} {x y : H}
    (hX : Ultra.vector U X = J x) (hY : Ultra.vector U Y = J y) :
    Tendsto (fun i => ⟪X.val i,Y.val i⟫_ℂ) U (𝓝 ⟪x,y⟫_ℂ) := by
  have ht := Ultra.inner_vector U X Y
  rwa [hX,hY,J.inner_map_map] at ht

theorem trial_eq (Ω : H) (u : Trial A B) :
    trialData Ω u = ((⟪Ω,u.joint Ω⟫_ℂ).re,(⟪u.joint Ω,u.joint Ω⟫_ℂ).re,
      (⟪u.reference Ω,u.reference Ω⟫_ℂ).re) :=
  Prod.ext rfl (Prod.ext (inner_self_eq_norm_sq (𝕜 := ℂ) (u.joint Ω)).symm
    (inner_self_eq_norm_sq (𝕜 := ℂ) (u.reference Ω)).symm)

theorem Local.trial {n : ι → ℕ} (hn : Tendsto n U atTop) (ha : Local J A D) (hb : Local J B F)
    (hX : Ultra.vector U X = J Ω) (u : Trial A B) :
    ∃ v : ∀ i, Trial (D i) (F i), Tendsto (fun i => trialData (X.val i) (v i)) U (𝓝 (trialData Ω u)) := by
  let f (j : Fin u.n) (b : Bool) := if b then u.right j Ω else Ω
  choose L hL heL using fun j => ha.acts hn (f j) (u.mem_left j)
  choose R hR heR using fun j => hb.acts hn (fun _ : Unit => Ω) (u.mem_right j)
  let v (i) : Trial (D i) (F i) :=
    ⟨u.n,fun j => (L j).val i,fun j => (R j).val i,fun j => hL j i,fun j => hR j i⟩
  have hj (j : Fin u.n) : Ultra.vector U (Ultra.act (L j) (Ultra.act (R j) X)) =
      J (u.left j (u.right j Ω)) := by
    rw [← Ultra.operator_vector,← Ultra.operator_vector,hX,(heR j ()).1]
    exact (heL j true).1
  have hl (j : Fin u.n) : Ultra.vector U (Ultra.act (adjointFamily (L j)) X) =
      J (star (u.left j) Ω) := by
    rw [← Ultra.operator_vector,adjoint_action,hX]
    exact (heL j false).2
  have hr (j : Fin u.n) : Ultra.vector U (Ultra.act (adjointFamily (R j)) X) =
      J (star (u.right j) Ω) := by
    rw [← Ultra.operator_vector,adjoint_action,hX]
    exact (heR j ()).2
  have h₁ := tendsto_finsetSum Finset.univ fun i _ => inner_limit hX (hj i)
  have h₂ := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => inner_limit (hj i) (hj j)
  have h₃ := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (inner_limit (hl i) (hl j)).mul (inner_limit (hr i) (hr j))
  refine ⟨v,?_⟩
  simp only [trial_eq,Trial.joint,Trial.reference,sum_inner]
  simp only [inner_sum,TensorProduct.inner_tmul]
  exact (Complex.continuous_re.continuousAt.tendsto.comp h₁).prodMk_nhds
    ((Complex.continuous_re.continuousAt.tendsto.comp h₂).prodMk_nhds
      (Complex.continuous_re.continuousAt.tendsto.comp h₃))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
