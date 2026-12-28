module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Orbit

/-!
# Equality of the real polynomial and von Neumann vacuum spaces

Moving the commutant through the letters one by one proves the
reverse inclusion without differentiating a product on the vacuum.
Consequently comparison of scalar moments is equivalent to the
actual equality of the two real Hilbert space projections.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular
open Complex ClosedSubmodule Inversion
open scoped InnerProductSpace ComplexConjugate Topology Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E}
    {W : JointDistribution 2 (Fin 2)} {D D₀ V : Set (Point 2)}
    {B : E →L[ℂ] E} {Δ c : ℝ}

namespace Pulses

variable (hp : Pulses J M D) (had : ∀ i, J.adjoint i = i)

include hp had

private theorem move_complex (hB : B ∈ M.commutant) (i : Fin 2)
    (f : SchwartzMap (Point 2) ℂ) (hc : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ D)
    (x y : J.domain) :
    ⟪B x.val, (J.act i f y).val⟫_ℂ =
      ⟪B (J.act (J.adjoint i) (JointField.conjugate f) x).val, y.val⟫_ℂ := by
  let u := f.postcompCLM Complex.reCLM
  let v := f.postcompCLM Complex.imCLM
  have hu : Inside D u := ⟨hc.comp_left (g := Complex.re) rfl,
    (tsupport_comp_subset (g := Complex.re) rfl _).trans hs⟩
  have hv : Inside D v := ⟨hc.comp_left (g := Complex.im) rfl,
    (tsupport_comp_subset (g := Complex.im) rfl _).trans hs⟩
  have he (z) : f z = (u z : ℂ) + I * (v z : ℂ) := by
    rw [mul_comm I]
    exact (Complex.re_add_im (f z)).symm
  have h₁ : f = JointField.complexify u + I • JointField.complexify v :=
    SchwartzMap.ext he
  have h₂ : JointField.conjugate f =
      JointField.complexify u + (-I) • JointField.complexify v := by
    refine SchwartzMap.ext fun z => ?_
    change conj (f z) = (u z : ℂ) + (-I) * (v z : ℂ)
    rw [he, map_add, map_mul, conj_ofReal, conj_I, conj_ofReal]
  rw [had, h₂, h₁, map_add, map_smul, map_add, map_smul]
  change ⟪B x.val, (field J i u y).val + I • (field J i v y).val⟫_ℂ =
    ⟪B ((field J i u x).val + (-I) • (field J i v x).val), y.val⟫_ℂ
  rw [map_add, map_smul, inner_add_right, inner_add_left, inner_smul_left,
    inner_smul_right, map_neg, conj_I, neg_neg, hp.weak i hu B hB, hp.weak i hv B hB]

theorem move_word (hB : B ∈ M.commutant) {w : List (JointField.Letter 2 (Fin 2))}
    (hw : JointField.IsLocalWord D w) (x y : J.domain) :
    ⟪B x.val, (J.word w y).val⟫_ℂ = ⟪B (J.word (J.starWord w) x).val, y.val⟫_ℂ := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have he : J.word (J.starWord (a :: w)) x =
        J.word (J.starWord w) (J.act (J.adjoint a.1) (JointField.conjugate a.2) x) := by
      simp only [JointField.word, JointField.starWord, List.reverse_cons, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton]
      rfl
    rw [he]
    obtain ⟨hc,hs⟩ := hw a List.mem_cons_self
    exact (hp.move_complex had hB a.1 a.2 hc hs x (J.word w y)).trans
      (ih (fun b hb => hw b (List.mem_cons_of_mem a hb)) _)

theorem trial_mem (hM : Cyclic M.commutant J.vacuum.val) {y : E} (hy : y ∈ trials J D) :
    y ∈ localSpace M J.vacuum.val := by
  have he := localSpace_commutant hM
  rw [VonNeumannAlgebra.commutant_commutant] at he
  rw [he, mem_symplComp_iff]
  intro z hz
  have hc : IsClosed {v : E | (⟪v, y⟫_ℂ).im = 0} := isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hc hz
  rintro _ ⟨B,hB,hs,rfl⟩
  obtain ⟨w,hw,d,rfl⟩ := hy
  have h : ⟪B J.vacuum.val, J.vector w⟫_ℂ =
      conj ⟪B J.vacuum.val, J.vector (J.starWord w)⟫_ℂ := by
    rw [inner_conj_symm, ← (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs).apply_clm]
    exact hp.move_word had hB hw J.vacuum J.vacuum
  change (⟪B J.vacuum.val, d • J.vector w + conj d • J.vector (J.starWord w)⟫_ℂ).im = 0
  rw [inner_add_right, inner_smul_right, inner_smul_right, h, add_im, mul_im, mul_im,
    conj_re, conj_re, conj_im, conj_im]
  ring

theorem local_eq (hM : Cyclic M.commutant J.vacuum.val)
    (hd : (localSpace M J.vacuum.val : Set E) ⊆
      closure (Submodule.span ℝ (trials J D) : Set E)) :
    closure (Submodule.span ℝ (trials J D) : Set E) = (localSpace M J.vacuum.val : Set E) := by
  have hs : Submodule.span ℝ (trials J D) ≤ (localSpace M J.vacuum.val).toSubmodule :=
    Submodule.span_le.mpr fun _ hy => hp.trial_mem had hM hy
  exact Set.Subset.antisymm (closure_minimal hs (localSpace M J.vacuum.val).isClosed) hd

end Pulses

theorem Sector.comparison_iff_projection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : Sector J D H)
    (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (ht : TwoPoint J Δ c) (hp : Pulses J M D) (hM : Cyclic M.commutant J.vacuum.val)
    (hsub : D₀ ⊆ D)
    (hd : (localSpace M J.vacuum.val : Set E) ⊆
      closure (Submodule.span ℝ (trials J D) : Set E)) :
    Comparison W Δ c D D₀ ↔ ∀ f, Inside D₀ f →
      proj (localSpace M J.vacuum.val) (I • leg J 0 f) =
        A.embed (proj A.space.toClosedSubmodule (I • A.vector f)) := by
  rw [comparison_iff hr had hw ht, NoGain]
  have hle (x : H) (hx : x ∈ A.space.toClosedSubmodule) :
      A.embed x ∈ localSpace M J.vacuum.val := by
    have hc : IsClosed (A.embed ⁻¹' (localSpace M J.vacuum.val : Set E)) :=
      (localSpace M J.vacuum.val).isClosed.preimage A.embed.continuous
    refine closure_minimal ?_ hc (show x ∈ closure (windows A.vector D) from A.full.symm ▸ hx)
    rintro _ ⟨f,hf,rfl⟩
    change A.embed (A.vector f) ∈ localSpace M J.vacuum.val
    rw [A.apply _ hf]
    exact hp.leg_mem 0 hf
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  have h := no_gain_iff A.embed hle (I • A.vector f) A.full (hp.local_eq had hM hd)
  rw [← optimum_image A.embed, A.image, map_smul, A.apply _ ⟨hf.1, hf.2.trans hsub⟩] at h
  exact h

theorem Entire.System.local_eq {P : Set RealTest} (S : Entire.System J P)
    (hl : J.IsLocal) (hw : J.Represents W) (hW : IsWightmanMultiplet W)
    (ht : Entire.Tests P D) (he : Entire.Tests P V)
    {b : Point 2} (hv : V ∈ 𝓝 b) (hs : V ⊆ exterior D) :
    closure (Submodule.span ℝ (trials J D) : Set E) =
      (localSpace (S.algebra D) J.vacuum.val : Set E) := by
  have hM := Reeh.cyclic S.regular S.adjoint hw hW (S.external hl hs he) hv
  exact (S.pulses ht).local_eq S.adjoint hM
    (dense_of_expansion (S.algebra_eq D).subset S.expands)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
