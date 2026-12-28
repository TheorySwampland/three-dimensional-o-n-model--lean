module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Weak.Pulse
public import QFTInfra.WightmanAxiom.Affiliation

/-!
# Local pulses on the given common domain

Graph affiliation implies the weak local identity. It is also
enough to know this weak identity on any family approaching each
real local window in the Schwartz topology.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {i : Fin 2} {f : RealTest}
    {D : Set (Point 2)}

theorem Weak.of_affiliated (hr : J.IsRegular) (had : J.adjoint i = i)
    (ha : IsAffiliated (J.letterOp (i, JointField.complexify f)) M) : Weak J M i f := by
  intro B hb u v
  let T := J.letterOp (i, JointField.complexify f)
  have he : JointField.conjugate (JointField.complexify f) = JointField.complexify f := by
    refine SchwartzMap.ext fun x => ?_
    exact Complex.conj_ofReal _
  have hu : (u.val, (field J i f u).val) ∈ T.closure.graph := by
    rw [← ha.1.graph_closure_eq_closure_graph]
    exact T.graph.le_topologicalClosure (T.mem_graph u)
  have h := ha.2 B hb _ hu
  rw [← ha.1.graph_closure_eq_closure_graph] at h
  have hc : IsClosed {p : E × E | ⟪p.1, (field J i f v).val⟫_ℂ = ⟪p.2, v.val⟫_ℂ} :=
    isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
  refine closure_minimal ?_ hc h
  intro p hp
  obtain ⟨y, rfl⟩ := T.mem_graph_iff'.mp hp
  change ⟪y.val, (field J i f v).val⟫_ℂ = ⟪(field J i f y).val, v.val⟫_ℂ
  have hh := hr.adjoint i (JointField.complexify f) (show J.domain from y) v
  rw [had, he] at hh
  exact hh.symm

theorem Pulses.of_affiliated (hr : J.IsRegular) (had : ∀ a, J.adjoint a = a)
    (ha : ∀ i, J.AffiliatedOn i D M) : Pulses J M D := by
  refine Pulses.of_weak hr fun i f hf => Weak.of_affiliated hr (had _) ?_
  exact ha i (JointField.complexify f) (hf.1.comp_left Complex.ofReal_zero)
    ((tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero f).trans hf.2)

theorem Pulses.of_approximation (hr : J.IsRegular) {P : Set RealTest}
    (hd : ∀ f, Inside D f → f ∈ closure P)
    (hp : ∀ i f, f ∈ P → Weak J M i f) : Pulses J M D := by
  refine Pulses.of_weak hr fun i f hf B hb u v => ?_
  have hc (x : J.domain) : Continuous (fun g : RealTest => (field J i g x).val) :=
    (hr.continuous i x).comp JointField.complexify.continuous
  have hs : IsClosed {g : RealTest |
      ⟪B u.val, (field J i g v).val⟫_ℂ = ⟪B (field J i g u).val, v.val⟫_ℂ} :=
    isClosed_eq (continuous_const.inner (hc v)) ((B.continuous.comp (hc u)).inner continuous_const)
  exact closure_minimal (fun g hg => hp i g hg B hb u v) hs (hd f hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
