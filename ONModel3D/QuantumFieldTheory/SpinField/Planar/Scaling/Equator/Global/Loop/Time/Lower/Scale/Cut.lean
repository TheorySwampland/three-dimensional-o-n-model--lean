module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.System
public import UniqueCFT.Geometry.Wedge.Profile
import Mathlib.Tactic.Ring

/-! Transfer the geometric plane approximants and the modular reflection to disk units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {f : Profile} {r t : ℝ}

theorem roof (hr : 0 < r) (hf : Roof f) : Roof (dilation r f) := by
  induction hf with
  | zero =>
    rw [show dilation r 0 = 0 from funext fun _ => mul_zero _]
    exact Roof.zero
  | @hat z h k hh hk =>
    have he : dilation r (tent z h k) = tent (r*z) (r*h) k := by
      funext x
      rw [dilation,tent,tent,mul_max_of_nonneg _ _ hr.le,mul_zero,mul_sub,mul_left_comm r k]
      have hv : r * |x/r-z| = |x-r*z| := by
        conv_lhs => lhs; rw [← abs_of_pos hr]
        rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hr.ne']
      rw [hv]
    rw [he]
    exact Roof.hat (mul_nonneg hr.le hh) hk
  | join _ _ hx hy =>
    unfold dilation
    simpa only [dilation,mul_max_of_nonneg _ _ hr.le] using Roof.join hx hy

theorem upper_slice (hr : 0 < r) (t : ℝ) (f : Profile) :
    upperSlice t (dilation r f) ⊆ r • upperSlice t f := by
  intro p hp
  obtain ⟨q,rfl⟩ := (MulAction.surjective₀ hr.ne' :
    Function.Surjective (r • · : Point → Point)) p
  rw [smul_mem_smul_set_iff₀ hr.ne']
  simpa only [upperSlice,mem_ofPred_eq,dilation,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_div_cancel_left₀ _ hr.ne',mul_left_comm t r,mul_right_inj' hr.ne',
    mul_lt_mul_iff_right₀ hr] using hp

theorem lower_slice (hr : 0 < r) (t : ℝ) (f : Profile) :
    lowerSlice t (dilation r f) ⊆ r • lowerSlice t f := by
  intro p hp
  obtain ⟨q,rfl⟩ := (MulAction.surjective₀ hr.ne' :
    Function.Surjective (r • · : Point → Point)) p
  rw [smul_mem_smul_set_iff₀ hr.ne']
  simpa only [lowerSlice,mem_ofPred_eq,dilation,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_div_cancel_left₀ _ hr.ne',mul_left_comm t r,mul_right_inj' hr.ne',
    mul_lt_mul_iff_right₀ hr] using hp

def inclined (s : ℝ) (h : PlaneCut N.alg t (dilation (exp s) f)) :
    PlaneCut (units N s).alg t f where
  above := h.above
  below := h.below
  dual := h.dual
  above_le U ho hi := h.above_le (exp s • U) (ho.smul₀ (exp_pos s).ne')
    ((upper_slice (exp_pos s) t f).trans (image_mono hi))
  below_le U ho hi := h.below_le (exp s • U) (ho.smul₀ (exp_pos s).ne')
    ((lower_slice (exp_pos s) t f).trans (image_mono hi))

theorem generic (s : ℝ) (h : GenericPlane N (dilation (exp s) f)) :
    GenericPlane (units N s) f := by
  intro d hd
  obtain ⟨t,a,ht,ha,he,⟨u⟩⟩ := h d hd
  have hc : dilation a (dilation (exp s) f) = dilation (exp s) (dilation a f) := by
    funext x
    rw [dilation,dilation,dilation,dilation,div_right_comm x a (exp s),mul_left_comm]
  rw [hc] at u
  exact ⟨t,a,ht,ha,he,⟨inclined s u⟩⟩

variable {S : UniqueCFT.Geometry.Wedge.System H}

def reflection (h : Reflection S) (s : ℝ) : Reflection (system S s) where
  mirror := h.mirror
  base := by
    change h.mirror ((units S.net s).cut 0) = ((units S.net s).cut 0).commutant
    rw [base,h.base]
  geometric U ho := by
    change h.mirror ((units S.net s).alg U) = (units S.net s).alg _
    rw [alg,alg,h.geometric _ (ho.smul₀ (exp_pos s).ne'),reflected]
  reverse {f} hf t := by
    change h.mirror (conjugate (S.flow (dilation (exp s) f) t) ((units S.net s).cut 0)) =
      conjugate _ (h.mirror ((units S.net s).cut 0))
    rw [base]
    exact h.reverse (allowed (exp_pos s) hf) t

def cuts (D : CutData S) (s : ℝ) : CutData (system S s) where
  reflection := reflection D.reflection s
  strong := strong D.strong s
  translation := translation D.translation s
  covariant := covariant D.covariant s
  locality := local_net D.locality s
  plane f hf := generic s (D.plane (dilation (exp s) f) (roof (exp_pos s) hf))

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
