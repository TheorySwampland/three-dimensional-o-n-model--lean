module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Exchange

/-! The exchange price with separate bounds for the centres and for the
auxiliary sites. After a prefix the centres are read in the damaged state
and the auxiliary sites at a smaller scale, so the two bounds differ. The
ordinary local unit `U` is paid once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open Relative.Weak Bridge.Arm

variable {J : Relative.Weak.State} {f : Site → Site} {X Y : List Site} {w t : Site}
  {U V H a C K : ℝ} {m : ℕ}

theorem split_price (r : Receiver J f X w a U V H)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hX : X.length ≤ m)
    (hl : (U/4)^X.length ≤ J.read (Relative.Weak.pad f X))
    (hc : ∀ z ∈ X, J.read (Relative.Weak.source X Y z t) ≤ C)
    (hf : ∀ z ∈ X, J.read (Relative.Weak.source X Y (f z) t) ≤ K) :
    a * J.read (Relative.Weak.source X Y w t) * U ≤ Relative.Weak.overhead m * (C * V + K) * H := by
  have hU := r.ordinary
  have hV := r.double
  have hH := r.price
  have hF : ((X.length+1).factorial : ℝ) ≤ (m+1).factorial :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.succ_le_succ hX))
  have hF' : ((X.length).factorial : ℝ) ≤ (m+1).factorial :=
    Nat.cast_le.mpr (Nat.factorial_le (hX.trans (Nat.le_succ _)))
  let D := (C * V + K) * H * (m+1).factorial * U^X.length
  have hb (z) (hz : z ∈ X++X.map f) : Relative.Weak.pay J f X Y w t a z ≤ D / U := by
    rw [le_div_iff₀ hU]
    unfold Relative.Weak.pay
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨T,hT⟩ := Relative.Weak.remove h
      have hx : U^X.length = U^T.length * U := by
        rw [hT.length_eq,List.length_cons,pow_succ]
      have h1 := mul_le_mul (hc _ h) (r.received hT) (mul_nonneg r.radius (J.nonneg _)) hC
      have h2 : C * ((X.length+1).factorial * U^T.length * (V*H)) ≤
          C * ((m+1).factorial * U^T.length * (V*H)) := by gcongr
      have he : D = C * ((m+1).factorial * U^T.length * (V*H)) * U +
          K * H * (m+1).factorial * (U^T.length * U) := by
        unfold D; rw [hx]; ring
      rw [he]
      refine (mul_le_mul_of_nonneg_right (h1.trans h2) hU.le).trans
        (le_add_of_nonneg_right (by positivity))
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨T,hT⟩ := Relative.Weak.remove hx
    have hx' : U^X.length = U^T.length * U := by
      rw [hT.length_eq,List.length_cons,pow_succ]
    have h1 := mul_le_mul (hf _ hx) (r.sent hT) (mul_nonneg r.radius (J.nonneg _)) hK
    have h2 : K * ((X.length).factorial * U^T.length * H) ≤
        K * ((m+1).factorial * U^T.length * H) := by gcongr
    have he : D = C * V * H * (m+1).factorial * U^X.length +
        K * ((m+1).factorial * U^T.length * H) * U := by
      unfold D; rw [hx']; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right (h1.trans h2) hU.le).trans
      (le_add_of_nonneg_left (by positivity))
  have hu := (Relative.Weak.exchange r Y t).trans (legSum_mono hb)
  rw [legSum_const,List.length_append,List.length_map] at hu
  have hx : ((X.length+X.length:ℕ):ℝ) ≤ 2*m := by exact_mod_cast (show _ ≤ 2*m by omega)
  have hd := hu.trans (mul_le_mul_of_nonneg_right hx (by positivity))
  have he := (mul_le_mul_of_nonneg_left hl (mul_nonneg r.radius (J.nonneg _))).trans hd
  have hp : 0 ≤ a * J.read (Relative.Weak.source X Y w t) := mul_nonneg r.radius (J.nonneg _)
  have h4 : (4:ℝ)^X.length ≤ 4^m := pow_le_pow_right₀ (by norm_num) hX
  have key : a * J.read (Relative.Weak.source X Y w t) * U * U^X.length ≤
      (2*m * (m+1).factorial * 4^X.length * ((C * V + K) * H)) * U^X.length := by
    have hq := mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 4^X.length * U)
    rw [div_pow] at hq
    calc a * J.read (Relative.Weak.source X Y w t) * U * U^X.length
        = a * J.read (Relative.Weak.source X Y w t) * (U^X.length / 4^X.length) * (4^X.length * U) := by
          field_simp
      _ ≤ 2*m * (D/U) * (4^X.length * U) := hq
      _ = _ := by unfold D; field_simp
  have key2 := le_of_mul_le_mul_right key (pow_pos hU _)
  refine key2.trans ?_
  unfold Relative.Weak.overhead
  have hq : 0 ≤ (C * V + K) * H := by positivity
  have hm : (0:ℝ) ≤ 2*m * (m+1).factorial := by positivity
  calc 2*m * (m+1).factorial * 4^X.length * ((C * V + K) * H)
      ≤ 2*m * (m+1).factorial * 4^m * ((C * V + K) * H) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
