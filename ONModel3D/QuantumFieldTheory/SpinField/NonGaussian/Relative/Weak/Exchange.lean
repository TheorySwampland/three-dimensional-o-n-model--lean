module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Receiver

/-! Open the difference current at the negative outside leg.
All positive ends in the difference are original or auxiliary labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)

variable {J : State} {f : Site → Site} {X Y : List Site} {x w t : Site}
  {U V H a C : ℝ} {m : ℕ}

def source (X Y : List Site) (w t : Site) :=
  (labels X / labels Y)^2 / (evaluation w * evaluation t)

def pay (J : State) (f : Site → Site) (X Y : List Site) (w t : Site) (a : ℝ) (z : Site) :=
  J.read (source X Y z t) * (a * J.read (pad f X * evaluation z / evaluation w))

private theorem algebra (X Y : List Site) (w t : Site) (f : Site → Site) :
    (source X Y w t)⁻¹ / (pad f X)⁻¹ =
      evaluation w * labels (t::(Y++Y)) / labels (X++X.map f) := by
  simp only [source,pad,sq,labels_cons,labels_append]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_inv,ofMul_div]
  abel

theorem exchange (r : Receiver J f X w a U V H) (Y : List Site) (t : Site) :
    a * J.read (source X Y w t) * J.read (pad f X) ≤
      legSum (X++X.map f) (pay J f X Y w t a) := by
  have he := J.leg _ _ _ _ _ (algebra X Y w t f)
  rw [J.inv,J.inv] at he
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he r.radius).trans_eq ?_
  rw [← legSum_mul]
  apply legSum_congr
  intro z _
  rw [← J.inv ((source X Y w t)⁻¹ * evaluation z / evaluation w),
    ← J.inv ((pad f X)⁻¹ * evaluation w / evaluation z),pay,mul_left_comm a]
  congr 2
  · unfold source
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_inv,ofMul_div]
    abel
  · congr 1
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_inv,ofMul_div]
    abel

def overhead (m : ℕ) : ℝ := (2*m * ((m+1).factorial:ℝ)) * 4^m

theorem overhead_pos (hm : 0 < m) : 0 < overhead m := by unfold overhead; positivity

theorem remove {z : Site} (hz : z ∈ X) : ∃ T, X.Perm (z::T) := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hz
  exact ⟨p++q,List.perm_middle⟩

theorem price (r : Receiver J f X w a U V H)
    (hC : 0 ≤ C) (hX : X.length ≤ m) (hm : 0 < m)
    (hl : (U/4)^X.length ≤ J.read (pad f X))
    (hc : ∀ z ∈ X, J.read (source X Y z t) ≤ C * V^(m-1) * U)
    (hf : ∀ z ∈ X, J.read (source X Y (f z) t) ≤ C * V^m * U) :
    a * J.read (source X Y w t) ≤ overhead m * C * V^m * H := by
  have hU := r.ordinary
  have hV := r.double
  have hH := r.price
  let D := C * V^m * H * (m+1).factorial * U^X.length
  have hn : 0 ≤ D := by unfold D; positivity
  have hb (z) (hz : z ∈ X++X.map f) : pay J f X Y w t a z ≤ D := by
    unfold pay
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨T,hT⟩ := remove h
      refine (mul_le_mul (hc _ h) (r.received hT) (mul_nonneg r.radius (J.nonneg _))
        (by positivity)).trans ?_
      have hn' := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.factorial_le (Nat.succ_le_succ hX)))
        (by positivity : 0 ≤ C * V^(m-1) * U * (U^T.length * (V*H)))
      unfold D
      rw [show U^X.length = U^T.length * U by rw [hT.length_eq,List.length_cons,pow_succ]]
      have he : V^m = V^(m-1)*V := by rw [← pow_succ,Nat.sub_add_cancel hm]
      rw [he]
      linarith only [hn']
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨T,hT⟩ := remove hx
    refine (mul_le_mul (hf _ hx) (r.sent hT) (mul_nonneg r.radius (J.nonneg _))
      (by positivity)).trans ?_
    have hn' := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.factorial_le (hX.trans (Nat.le_succ _))))
      (by positivity : 0 ≤ C * V^m * U * (U^T.length * H))
    unfold D
    rw [show U^X.length = U^T.length * U by rw [hT.length_eq,List.length_cons,pow_succ]]
    linarith only [hn']
  have hu := (exchange r Y t).trans (legSum_mono hb)
  rw [legSum_const,List.length_append,List.length_map] at hu
  have hx : ((X.length+X.length:ℕ):ℝ) ≤ 2*m := by exact_mod_cast (show _ ≤ 2*m by omega)
  have hd := hu.trans (mul_le_mul_of_nonneg_right hx hn)
  have he := (mul_le_mul_of_nonneg_left hl (mul_nonneg r.radius (J.nonneg _))).trans hd
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  apply le_of_mul_le_mul_right _ (pow_pos hU X.length)
  refine he.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hX) (by positivity)).trans_eq ?_)
  unfold D overhead
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
end
