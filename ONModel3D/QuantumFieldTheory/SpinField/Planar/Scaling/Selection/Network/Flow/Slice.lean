module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Bordered

/-! Pass the inverse pairing and the contraction bound to an invariant subspace. In the finite coordinate space, a left inverse already forces the restriction to be onto. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open scoped InnerProductSpace

variable {H K W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Submodule ℝ H} {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K}
    {P : K →L[ℝ] W} {S : W →L[ℝ] K} {D : K →L[ℝ] K} {L : ℝ}

/-- An invariant physical subspace with its corresponding coordinates. -/
structure Slice (U : Submodule ℝ H) (t : H →L[ℝ] H) (f : K →L[ℝ] H) (g : H →L[ℝ] K)
    (P : K →L[ℝ] W) (S : W →L[ℝ] K) : Prop where
  retract : ∀ a, P (S a) = a
  moves : ∀ x : U, t x.val ∈ U
  writes : ∀ a, f (S a) ∈ U
  reads : ∀ x : U, S (P (g x.val)) = g x.val

namespace Slice

variable (h : Slice U t f g P S)

def step : U →L[ℝ] U := (t.comp U.subtypeL).codRestrict U h.moves

def inner : W →L[ℝ] U := (f.comp S).codRestrict U h.writes

def outer (_ : Slice U t f g P S) : U →L[ℝ] W := P.comp (g.comp U.subtypeL)

def dual (_ : Slice U t f g P S) (D : K →L[ℝ] K) : W →L[ℝ] W := P.comp (D.comp S)

variable (c : Control t f g D L)

include c

theorem left (a : W) : h.dual D (h.outer (h.inner a)) = a := by
  have hd (x : K) : D (g (f x)) = x := congrArg (fun T : K →L[ℝ] K => T x) c.dual
  change P (D (S (P (g (h.inner a).val)))) = a
  rw [h.reads]
  change P (D (g (f (S a)))) = a
  rw [hd,h.retract]

variable [FiniteDimensional ℝ W]

theorem right (a : W) : h.outer (h.inner (h.dual D a)) = a := by
  let A := h.outer.comp h.inner
  have hl : Function.LeftInverse (h.dual D) A := h.left c
  have hi : Function.Injective A := hl.injective
  obtain ⟨b,hb⟩ := (LinearMap.injective_iff_surjective (f := (A : W →ₗ[ℝ] W))).mp hi a
  change h.outer (h.inner b) = a at hb
  rw [← hb,h.left c]

theorem spread_dual (a : W) : S (h.dual D a) = D (S a) := by
  have hd : D (g (f (S (h.dual D a)))) = S (h.dual D a) :=
    congrArg (fun T : K →L[ℝ] K => T (S (h.dual D a))) c.dual
  have hr : S (h.outer (h.inner (h.dual D a))) = g (f (S (h.dual D a))) :=
    h.reads (h.inner (h.dual D a))
  rw [h.right c] at hr
  exact hd.symm.trans (congrArg D hr.symm)

theorem rest (x : U) :
    (Channel.rest h.step h.inner h.outer (h.dual D) x).val = Channel.rest t f g D x.val := by
  change t (x.val - f (S (h.dual D (P (g x.val))))) = t (x.val - f (D (g x.val)))
  rw [h.spread_dual c,h.reads]

theorem control (hl : 0 ≤ L) : Control h.step h.inner h.outer (h.dual D) L := by
  refine ⟨fun x y => c.adjoint x.val y.val,ContinuousLinearMap.ext (h.left c),
    ContinuousLinearMap.ext (h.right c),?_⟩
  refine (mul_le_mul_of_nonneg_left ?_ hl).trans c.contract
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change ‖(Channel.rest h.step h.inner h.outer (h.dual D) x).val‖ ≤ _
  rw [h.rest c]
  exact (Channel.rest t f g D).le_opNorm x.val

end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
