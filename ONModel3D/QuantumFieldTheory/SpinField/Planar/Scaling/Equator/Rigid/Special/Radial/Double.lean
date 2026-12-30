module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! A closed subspace of pairs which is invariant under the diagonal action
of a self-adjoint family is invariant under its whole double commutant.
The projection onto the subspace is a matrix of operators in the commutant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {X V : H →L[𝕜] H}

/-- The same bounded operator acts on both entries of a pair. -/
def double (X : H →L[𝕜] H) : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 H H).symm.toContinuousLinearMap ∘L
    (X.prodMap X) ∘L (WithLp.prodContinuousLinearEquiv 2 𝕜 H H).toContinuousLinearMap

@[simp] theorem double_fst (z : WithLp 2 (H × H)) : (double X z).fst = X z.fst := rfl

@[simp] theorem double_snd (z : WithLp 2 (H × H)) : (double X z).snd = X z.snd := rfl

variable (𝕜) in
private def first : H →L[𝕜] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 H H).symm.toContinuousLinearMap ∘L .inl 𝕜 H H

variable (𝕜) in
private def second : H →L[𝕜] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 H H).symm.toContinuousLinearMap ∘L .inr 𝕜 H H

private theorem split (z : WithLp 2 (H × H)) :
    first 𝕜 z.fst + second 𝕜 z.snd = z := by
  apply WithLp.ofLp_injective
  ext
  · exact add_zero z.fst
  · exact zero_add z.snd

private theorem double_first (x : H) : double X (first 𝕜 x) = first 𝕜 (X x) := by
  apply WithLp.ofLp_injective
  ext
  · rfl
  · exact map_zero X

private theorem double_second (x : H) : double X (second 𝕜 x) = second 𝕜 (X x) := by
  apply WithLp.ofLp_injective
  ext
  · exact map_zero X
  · rfl

variable [CompleteSpace H]

theorem double_adjoint (x y : WithLp 2 (H × H)) :
    ⟪double X x,y⟫_𝕜 = ⟪x,double X.adjoint y⟫_𝕜 := by
  simp only [WithLp.prod_inner_apply,WithLp.ofLp_fst,WithLp.ofLp_snd,double_fst,double_snd,
    ContinuousLinearMap.adjoint_inner_right]

private theorem project {K : Submodule 𝕜 (WithLp 2 (H × H))} [K.HasOrthogonalProjection]
    (h : ∀ z ∈ K, double X z ∈ K) (hs : ∀ z ∈ K, double X.adjoint z ∈ K)
    (z : WithLp 2 (H × H)) : K.starProjection (double X z) = double X (K.starProjection z) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (h _ (Submodule.starProjection_apply_mem _ _)) ?_
  rw [← map_sub,Submodule.mem_orthogonal']
  intro u hu
  rw [double_adjoint]
  exact (Submodule.mem_orthogonal' _ _).mp (K.sub_starProjection_mem_orthogonal z) _ (hs _ hu)

/-- Invariance of a closed space of pairs extends to the double commutant. -/
theorem double_mem {S : Set (H →L[𝕜] H)} (hs : ∀ X ∈ S, X.adjoint ∈ S)
    {K : Submodule 𝕜 (WithLp 2 (H × H))} (hc : IsClosed (K : Set (WithLp 2 (H × H))))
    (hK : ∀ X ∈ S, ∀ z ∈ K, double X z ∈ K)
    (hV : ∀ C : H →L[𝕜] H, (∀ X ∈ S, X ∘L C = C ∘L X) → V ∘L C = C ∘L V)
    {z : WithLp 2 (H × H)} (hz : z ∈ K) : double V z ∈ K := by
  have : CompleteSpace K := hc.completeSpace_coe
  let P := K.starProjection
  have hb (f : H →L[𝕜] WithLp 2 (H × H)) (g : WithLp 2 (H × H) →L[𝕜] H)
      (hf : ∀ (X : H →L[𝕜] H) x, double X (f x) = f (X x))
      (hg : ∀ (X : H →L[𝕜] H) z, g (double X z) = X (g z)) (x : H) :
      V (g (P (f x))) = g (P (f (V x))) := by
    refine congrArg (fun T : H →L[𝕜] H => T x) (hV (g ∘L P ∘L f) fun X hx => ?_)
    ext y
    change X (g (P (f y))) = g (P (f (X y)))
    rw [← hf,project (hK X hx) (hK _ (hs X hx)),hg]
  have hP (z : WithLp 2 (H × H)) : double V (P z) = P (double V z) := by
    rw [← split (𝕜 := 𝕜) z,map_add,map_add,map_add,map_add,double_first,double_second]
    apply WithLp.ofLp_injective
    ext
    · exact congrArg₂ (· + ·)
        (hb (first 𝕜) (WithLp.fstL 2 𝕜 H H) (fun _ => double_first) (fun _ _ => rfl) _)
        (hb (second 𝕜) (WithLp.fstL 2 𝕜 H H) (fun _ => double_second) (fun _ _ => rfl) _)
    · exact congrArg₂ (· + ·)
        (hb (first 𝕜) (WithLp.sndL 2 𝕜 H H) (fun _ => double_first) (fun _ _ => rfl) _)
        (hb (second 𝕜) (WithLp.sndL 2 𝕜 H H) (fun _ => double_second) (fun _ _ => rfl) _)
  have he := hP z
  rw [Submodule.starProjection_eq_self_iff.mpr hz] at he
  exact Submodule.starProjection_eq_self_iff.mp he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
