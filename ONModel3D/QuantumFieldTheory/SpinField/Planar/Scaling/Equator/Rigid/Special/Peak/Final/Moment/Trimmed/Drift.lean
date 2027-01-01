module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative at each marked endpoint restores at most
thirteen powers of the common budget, with no loss in the
screening exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

open Source.Cloud (leg)
open Source.Insertion (cov)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G}
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b t u : ℝ}

open Guard (Scope)
open Moment.Trial (Tails)

variable {mode : Endpoint.Mode}

variable {b : Point 2 → ℝ}

theorem multiplier (h : Scope F Y w M a q p C l H U D E K f g ω)
    (hd : Drift F M a p C) (hb : Test 1 x b) (hx : depth x ≤ U) (hw : depth x ≤ 4*w.L)
    (flag : Bool) (z : Site) :
    |Inward.mark F a ω b 1 flag z| ≤ U^13 := by
  let y := if flag then (0:Point 2) else F.position z
  have he : y = F.position (if flag then 0 else z) := by
    unfold y
    split
    · exact (Frame.position_zero F).symm
    rfl
  have hp := zero_lt_one.trans_le h.resources.inner.one
  change |(1 : Site → ℝ) z*(Source.Insertion.drift F.ν (F.t+ω y)/a*b y)| ≤ _
  rw [Pi.one_apply,one_mul]
  by_cases hy : b y = 0
  · rw [hy,mul_zero,abs_zero]
    positivity
  have hv : ‖y‖ ≤ depth x := by
    have hz := Chart.near_support hb hy
    rw [dist_comm,dist_eq_norm] at hz
    unfold depth
    linarith only [hz,norm_sub_norm_le y x]
  have hm := (h.length U le_rfl).bounds (if flag then 0 else z)
    (by rw [← he]; exact hv.trans hw) (by rw [← he]; exact hv.trans hx)
  rw [← he] at hm
  have ha := h.packet.slice.size
  have hf := hd (ω y) hm.1
  have hc := (h.resources.costs U le_rfl).constant
  rw [abs_mul,abs_div,abs_of_pos ha]
  refine (mul_le_of_le_one_right (by positivity) (hb.bounded _)).trans ?_
  rw [div_le_iff₀ ha]
  exact hf.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hc ha.le) hm.2
    (exp_pos _).le (by positivity)).trans_eq (by ring))

theorem endpoint_bound (h : Pair F Y w M a q p C l H U D E K ℓ Z (order k m) f f' g ω)
    (ht : Long F w a f ω U α) (hα : 0 < α) (hk : (2*m:ℕ) ≤ (k:ℝ)*Y.η)
    (hk' : (2*m:ℕ) ≤ (k:ℝ)*α) (hd : Drift F M a p C)
    (hb : Test 1 x b) (hx : depth x ≤ U) (hw : depth x ≤ 4*w.L) (i : Fin 3) :
    |endpoint F w a f ω b 1 i - endpoint F (shrink w ℓ) a f' ω b 1 i| ≤
      2*paidTotal Z (Inward.amount Y)*U^87/ℓ^m := by
  rw [Inward.pair_split,Inward.pair_split,add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add
    (restore h (multiplier h.long hd hb hx hw true)
      (mode := (true,false)) (Or.inl rfl) ht hα hk hk' i)
    (restore h (multiplier h.long hd hb hx hw false)
      (mode := (false,true)) (Or.inr rfl) ht hα hk hk' i)).trans_eq ?_)
  ring

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
