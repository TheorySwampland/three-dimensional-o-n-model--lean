module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Inverse
import Mathlib.Tactic.NoncommRing

/-! Eliminate the first complementary insertion in the full resolvent
and compress the resulting identity to the channel space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew

open scoped Ring

variable {𝕜 X E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (f : E →L[𝕜] X) (g : X →L[𝕜] E) (D : E →L[𝕜] E) (t : X →L[𝕜] X)

local notation "C" => g.comp f
local notation "R" => remainder f g D
local notation "M" => markedSum R t
local notation "W" => core f g D t
local notation "T" => (1-t)⁻¹ʳ

private theorem identities (hDC : D*C = 1) (hCD : C*D = 1)
    (hU : IsUnit (1-R*t)) (hT : IsUnit (1-t)) :
    T = 1 + M + (M).comp (f.comp ((W⁻¹ʳ).comp (g.comp M))) ∧
      g.comp ((T).comp f) = C * W⁻¹ʳ * C := by
  let P := f.comp (D.comp g)
  let N := t*T
  let Q := D.comp (g.comp N)
  have hW := (unmarked_iff f g D t hDC hCD hU).mp hT
  have hTmul : (1-t)*T = 1 := Ring.mul_inverse_cancel _ hT
  have hsplit : T = 1+N := by
    apply ContinuousLinearMap.ext
    intro x
    have h : T x - N x = x :=
      congrArg (fun S : X →L[𝕜] X => S x) hTmul
    exact sub_eq_iff_eq_add.mp h
  have hfactor : (1-R*t)*T = 1+P*N := calc
    _ = (1-t)*T + P*N := by
      dsimp only [remainder,P,N]
      noncomm_ring
    _ = _ := by rw [hTmul]
  have hrepr : T = (1-R*t)⁻¹ʳ * (1+P*N) := calc
    _ = ((1-R*t)⁻¹ʳ * (1-R*t))*T := by rw [Ring.inverse_mul_cancel _ hU,one_mul]
    _ = _ := by rw [mul_assoc,hfactor]
  have hrenew : N = M + M*(P*N) := calc
    _ = t*((1-R*t)⁻¹ʳ * (1+P*N)) := congrArg (fun S => t*S) hrepr
    _ = _ := by rw [← mul_assoc,mul_add,mul_one]; rfl
  have hn (x : X) : N x = M x + M (f (Q x)) :=
    congrArg (fun S : X →L[𝕜] X => S x) hrenew
  have hCd (y : E) : C (D y) = y :=
    congrArg (fun S : E →L[𝕜] E => S y) hCD
  have hWq (x : X) : W (Q x) = g (M x) := calc
    _ = g (N x) - g (M (f (Q x))) := by
      change C (D (g (N x))) - g (M (f (Q x))) = _
      rw [hCd]
    _ = g (M x + M (f (Q x))) - g (M (f (Q x))) :=
      congrArg (fun y => g y - g (M (f (Q x)))) (hn x)
    _ = _ := by rw [map_add,add_sub_cancel_right]
  have hWinv (y : E) : W⁻¹ʳ (W y) = y :=
    congrArg (fun S : E →L[𝕜] E => S y) (Ring.inverse_mul_cancel _ hW)
  have hq (x : X) : Q x = W⁻¹ʳ (g (M x)) := by rw [← hWq,hWinv]
  constructor
  · have he : N = M + (M).comp (f.comp ((W⁻¹ʳ).comp (g.comp M))) := by
      apply ContinuousLinearMap.ext
      intro x
      change N x = M x + M (f (W⁻¹ʳ (g (M x))))
      rw [hn,hq]
    rw [hsplit,he,add_assoc]
  · have hCQ (x : X) : C (Q x) = g (N x) := hCd _
    have hWplus (y : E) : W y + g (M (f y)) = C y := by
      change C y - g (M (f y)) + g (M (f y)) = C y
      exact sub_add_cancel _ _
    apply ContinuousLinearMap.ext
    intro y
    change g (T (f y)) = C (W⁻¹ʳ (C y))
    calc
      _ = C y + g (N (f y)) := by
        rw [hsplit]
        exact map_add g _ _
      _ = C y + C (W⁻¹ʳ (g (M (f y)))) := by rw [← hCQ,hq]
      _ = C (W⁻¹ʳ (W y + g (M (f y)))) := by rw [map_add,hWinv,map_add]
      _ = _ := by rw [hWplus]

/-- The actual resolvent is the marked sum plus a channel correction. -/
theorem resolvent (hDC : D*C = 1) (hCD : C*D = 1)
    (hU : IsUnit (1-R*t)) (hT : IsUnit (1-t)) :
    T = 1 + M + (M).comp (f.comp ((W⁻¹ʳ).comp (g.comp M))) :=
  (identities f g D t hDC hCD hU hT).1

/-- Compressing both ends to the channel gives the normalized inverse. -/
theorem sandwich (hDC : D*C = 1) (hCD : C*D = 1)
    (hU : IsUnit (1-R*t)) (hT : IsUnit (1-t)) :
    g.comp ((T).comp f) = C * W⁻¹ʳ * C :=
  (identities f g D t hDC hCD hU hT).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew
end
