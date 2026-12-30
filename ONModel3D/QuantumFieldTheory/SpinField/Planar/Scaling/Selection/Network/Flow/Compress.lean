module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slice

/-! Every ladder coefficient on an invariant subspace is the compression of the full coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

namespace Slice

variable {H K W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {U : Submodule ℝ H} {t : H →L[ℝ] H} {f : K →L[ℝ] H}
    {g : H →L[ℝ] K} {P : K →L[ℝ] W} {S : W →L[ℝ] K} {D : K →L[ℝ] K} {L : ℝ}
    (h : Slice U t f g P S) (c : Control t f g D L)

include c

theorem rest_pow (x : U) (n : ℕ) :
    ((Channel.rest h.step h.inner h.outer (h.dual D)^n) x).val =
      (Channel.rest t f g D^n) x.val := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    let R := Channel.rest h.step h.inner h.outer (h.dual D)
    let T := Channel.rest t f g D
    change (R ((R^n) x)).val = T ((T^n) x.val)
    rw [h.rest c,ih]

theorem coefficient (n : ℕ) :
    Channel.coefficient h.step h.inner h.outer (h.dual D) n =
      P.comp ((Channel.coefficient t f g D n).comp S) := by
  apply ContinuousLinearMap.ext
  intro a
  change P (g (((Channel.rest h.step h.inner h.outer (h.dual D)^n)
    (h.step (h.inner (h.dual D a)))).val)) = P (g ((Channel.rest t f g D^n) (t (f (D (S a))))))
  rw [h.rest_pow c]
  change P (g ((Channel.rest t f g D^n) (t (f (S (h.dual D a)))))) = _
  rw [h.spread_dual c]

end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
