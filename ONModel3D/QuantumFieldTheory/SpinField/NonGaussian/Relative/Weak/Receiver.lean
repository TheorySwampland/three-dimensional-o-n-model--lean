module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Sink

/-! Bounds for the copy receiving the outside leg. Each terminal
three-point function with a weak endpoint is kept in the input price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)

variable {J : State} {f : Site → Site} {X T : List Site} {x w : Site} {U V H a : ℝ}

structure Receiver (J : State) (f : Site → Site) (X : List Site)
    (w : Site) (a U V H : ℝ) : Prop where
  radius : 0 ≤ a
  ordinary : 0 < U
  double : 0 ≤ V
  price : 0 ≤ H
  localPair : ∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ U
  localVisit : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, J.visit x (f y) (f z) ≤ V * U
  pair : ∀ z ∈ X, a * J.pair z w ≤ H
  visit : ∀ x ∈ X, ∀ y ∈ X, a * J.visit x w (f y) ≤ V * H

namespace Receiver

variable (r : Receiver J f X w a U V H)

include r in
theorem sent (hx : X.Perm (x::T)) :
    a * J.read (pad f X * evaluation (f x) / evaluation w) ≤
      X.length.factorial * U^T.length * H := by
  have hp := r.ordinary
  have hh := r.price
  have ht := J.sink w X (T.map f) [] r.radius hp.le zero_le_one
    (div_nonneg hh hp.le) (by simpa using hx.length_eq)
    (by
      intro z hz y hy
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact r.localPair _ hz _ ((tail_of_perm hx).2 hb))
    (fun z hz => by rw [one_mul,mul_div_cancel₀ _ hp.ne']; exact r.pair _ hz)
    (by
      intro Q _ hq
      rw [List.length_nil,eq_comm,List.length_eq_zero_iff] at hq
      rw [hq,div_self',J.one])
    (fun Q _ hq => by simp at hq)
  have he : pad f X * evaluation (f x) / evaluation w =
      labels (X++[]) / labels (w::T.map f) := by
    rw [pad,label_remove (show (X.map f).Perm (f x::T.map f) from hx.map f),
      List.append_nil,labels_cons]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  rw [he]
  refine ht.trans_eq ?_
  rw [List.length_map,hx.length_eq,List.length_cons,pow_succ]
  field_simp

include r in
theorem received (hx : X.Perm (x::T)) :
    a * J.read (pad f X * evaluation x / evaluation w) ≤
      (X.length+1).factorial * U^T.length * (V * H) := by
  obtain ⟨hx',hs⟩ := tail_of_perm hx
  have hp := r.ordinary
  have hv := r.double
  have hh := r.price
  have ht := J.sink w T (X.map f) [x,x] r.radius hp.le (mul_nonneg hv hp.le)
    (mul_nonneg hv hh) (by simp [hx.length_eq])
    (by
      intro z hz y hy
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact r.localPair _ (hs hz) _ hb)
    (fun z hz => by rw [mul_left_comm U,← mul_assoc V U H]; exact
      mul_le_mul_of_nonneg_left (r.pair z (hs hz)) (by positivity))
    (by
      intro Q hq hn
      match Q with
      | [b,c] =>
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (hq (show b ∈ [b,c] by simp))
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hq (show c ∈ [f y,c] by simp))
        simpa only [State.visit,labels_cons,labels_nil,mul_one,sq] using
          r.localVisit _ hx' _ hy _ hz
      | [] | [_] | _::_::_::_ => simp at hn)
    (by
      intro Q hq hn
      match Q with
      | [b] =>
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (hq (show b ∈ [b] by simp))
        simpa only [State.visit,labels_cons,labels_nil,mul_one,sq] using r.visit _ hx' _ hy
      | [] | _::_::_ => simp at hn)
  rw [List.length_map] at ht
  refine le_trans (le_of_eq ?_) ht
  rw [pad,label_remove hx,labels_append,labels_cons,labels_cons,labels_nil,labels_cons,mul_one]
  congr 2
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

end Receiver

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
end
