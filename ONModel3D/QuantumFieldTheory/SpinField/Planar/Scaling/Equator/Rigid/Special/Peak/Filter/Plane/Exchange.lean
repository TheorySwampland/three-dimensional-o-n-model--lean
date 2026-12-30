module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Interval
import Mathlib.Tactic.Ring

/-! The physical inverse converts the antiunitary exchange into the
ordered real product chart. The same inverse exchanges concentric
disks with their commuting algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow conjugate mem_conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Radial (Strong moved smooth near)
open Real (exp log)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {x y : H} {s t r b : ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (conjugate_commutant conjugate_mul)
open Thermal.Dose.Transport.Physical (Stage inverse inverse_apply Exchanges turn turn_apply disc)

variable [CompleteSpace H] {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {D : VonNeumannAlgebra H} {P : Set H} {J Θ : Conjugation H} {p : ℝ → H →L[ℂ] H}
    (S : Stage M D P Ω J Θ l p)
local notation "F" => inverse J Θ l 0

omit [CompleteSpace H] in
theorem inverse_zero (J Θ : Conjugation H) (l : Flow (Motion H)) (x : H) :
    inverse J Θ l 0 x = J.act (Θ.act x) := by
  rw [inverse_apply,mul_zero,l.zero]
  rfl

include S

theorem reversal (t : ℝ) : F * l t = l (-t) * F := by
  refine LinearIsometryEquiv.ext fun x => ?_
  change F (l t x) = l (-t) (F x)
  rw [inverse_zero,inverse_zero,S.commute_scale,S.flip_scale]

theorem exterior (hr : 0 < r) :
    conjugate F (M (disc r)) = (M (disc r⁻¹)).commutant := by
  have hv : F = Θ.act.trans J.act := LinearIsometryEquiv.ext (inverse_zero J Θ l)
  have hu : conjugate F (M (disc 1)) = (M (disc 1)).commutant := by
    rw [← S.inside,hv]
    conv_rhs => rw [← S.past 1 one_pos]
    refine VonNeumannAlgebra.ext fun A => ?_
    rw [mem_conjugate,J.mem_image,Θ.mem_image]
    refine iff_of_eq (congrArg (· ∈ M (disc 1)) (ContinuousLinearMap.ext fun x => ?_))
    change Θ.act.symm (J.act.symm (A (J.act (Θ.act x)))) =
      Θ.act (J.act (A (J.act (Θ.act x))))
    apply Θ.act.injective
    rw [Θ.act.apply_symm_apply,Θ.twice]
    apply J.act.injective
    rw [J.act.apply_symm_apply,J.twice]
  have hx : M (disc r) = conjugate (l (log r)) (M (disc 1)) := by
    rw [S.dilate _ _ one_pos,mul_one,Real.exp_log hr]
  rw [hx,← conjugate_mul,reversal S,conjugate_mul,hu,← conjugate_commutant,
    S.dilate _ _ one_pos,Real.exp_neg,Real.exp_log hr,mul_one]

theorem reversed_time (ht : ∀ s x, Θ.act (U s x) = U (-s) (Θ.act x)) (s : ℝ) :
    opposite U F s = turn J (U (-s)) := by
  refine LinearIsometryEquiv.ext fun x => ?_
  change F (U s (F x)) = _
  rw [inverse_zero,inverse_zero,ht,S.commute_flip,Θ.twice,turn_apply]

variable {u : Flow (Motion H)}

private theorem interchange (ht : ∀ s x, Θ.act (u s x) = u (-s) (Θ.act x))
    (h : Exchanges Ω J l u) (k v : ℝ) (hd : 0 < 1-k*v) :
    opposite u F k * u v =
      l (-log (1-k*v)) * u v * opposite u F k * l (-log (1-k*v)) := by
  have hV : F * F = 1 := LinearIsometryEquiv.ext (S.inverse_twice 0)
  have h₀ (W : Motion H) : F * (F * W) = W := by rw [← mul_assoc,hV,one_mul]
  have h₁ (v : ℝ) : F * opposite u F v * F = u v := by
    simp only [opposite,mul_assoc,hV,h₀,mul_one]
  have h₂ (t : ℝ) : F * l t * F = l (-t) := by
    rw [reversal S,mul_assoc,hV,mul_one]
  have he := h.exchange k (-v) (by rwa [mul_neg,← sub_eq_add_neg])
  rw [← reversed_time S ht,mul_neg,← sub_eq_add_neg] at he
  calc
    _ = F * (u k * opposite u F v) * F := by
      simp only [opposite,mul_assoc,hV,mul_one]
    _ = (F * l (log (1-k*v)) * F) * (F * opposite u F v * F) *
        (F * u k * F) * (F * l (log (1-k*v)) * F) := by
      rw [he]
      simp only [mul_assoc,h₀]
    _ = _ := by rw [h₁,h₂]; rfl

theorem relations (hs : Strong u) (ht : ∀ s x, Θ.act (u s x) = u (-s) (Θ.act x))
    (h : Exchanges Ω J l u) : Relations u F l := by
  refine ⟨⟨u.zero,u.add⟩,hs,S.heats.dilation,LinearIsometryEquiv.ext (S.inverse_twice 0),
    h.scale,reversal S,?_⟩
  intro k v hd
  let d := 1-k*v
  have hv : exp (-log d) = d⁻¹ := by rw [Real.exp_neg,Real.exp_log hd]
  have hm : opposite u F k * l (-log d) = l (-log d) * opposite u F (k/d) := by
    have he := h.scale (log d) (k/d)
    rw [Real.exp_log hd,mul_div_cancel₀ _ hd.ne'] at he
    rw [opposite,opposite,mul_assoc (F * u _),reversal S,neg_neg,
      ← mul_assoc, mul_assoc F (u _),← he,← mul_assoc F (l _),reversal S]
    simp only [mul_assoc]
  rw [interchange S ht h k v hd]
  change l (-log d) * u v * opposite u F k * l (-log d) = _
  rw [h.scale,hv,← div_eq_inv_mul,mul_assoc _ (opposite ..),hm,← mul_assoc,
    mul_assoc (u _) (l _),← l.add]
  rw [show -log d + -log d = -2*log d by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
