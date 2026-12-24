module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Price

/-! The exchange price with pads that keep only a fraction c of the unit, and
with the weak-leg price written as a sum over the centres. The receiving copy
then needs no separate bound on the weak leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open Relative.Weak Bridge.Arm

variable {J : Relative.Weak.State} {f : Site → Site} {X Y : List Site} {w t : Site}
  {U V H a C K : ℝ} {m : ℕ}

/-- The same price when the pads keep only a fraction c of the unit. -/
theorem split_price_ratio (r : Receiver J f X w a U V H) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hX : X.length ≤ m)
    (hl : (c*U/4)^X.length ≤ J.read (Relative.Weak.pad f X))
    (hc₁ : ∀ z ∈ X, J.read (Relative.Weak.source X Y z t) ≤ C)
    (hf : ∀ z ∈ X, J.read (Relative.Weak.source X Y (f z) t) ≤ K) :
    c^m * (a * J.read (Relative.Weak.source X Y w t) * U) ≤
      Relative.Weak.overhead m * (C * V + K) * H := by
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
      have h1 := mul_le_mul (hc₁ _ h) (r.received hT) (mul_nonneg r.radius (J.nonneg _)) hC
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
  have hcm : c^m ≤ c^X.length := pow_le_pow_of_le_one hc.le hc' hX
  have key : c^X.length * (a * J.read (Relative.Weak.source X Y w t) * U) * U^X.length ≤
      (2*m * (m+1).factorial * 4^X.length * ((C * V + K) * H)) * U^X.length := by
    have hq := mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 4^X.length * U)
    rw [div_pow,mul_pow] at hq
    calc c^X.length * (a * J.read (Relative.Weak.source X Y w t) * U) * U^X.length
        = a * J.read (Relative.Weak.source X Y w t) * (c^X.length * U^X.length / 4^X.length) *
            (4^X.length * U) := by field_simp
      _ ≤ 2*m * (D/U) * (4^X.length * U) := hq
      _ = _ := by unfold D; field_simp
  have key2 := le_of_mul_le_mul_right key (pow_pos hU _)
  calc c^m * (a * J.read (Relative.Weak.source X Y w t) * U)
      ≤ c^X.length * (a * J.read (Relative.Weak.source X Y w t) * U) :=
        mul_le_mul_of_nonneg_right hcm (mul_nonneg hp hU.le)
    _ ≤ _ := key2
    _ ≤ 2*m * (m+1).factorial * 4^m * ((C * V + K) * H) := by
        have hq : 0 ≤ (C * V + K) * H := by positivity
        gcongr
    _ = _ := by unfold Relative.Weak.overhead; ring

/-- The weak-leg price as a sum over the centres, so that no receiver needs to be built. -/
def weakPrice (J : Relative.Weak.State) (f : Site → Site) (X : List Site) (w : Site) (a V : ℝ) : ℝ :=
  (X.map fun z => a * J.pair z w).sum +
    V⁻¹ * (X.map fun x => (X.map fun y => a * J.visit x w (f y)).sum).sum

private theorem map_sum_nonneg {L : List Site} {F : Site → ℝ} (h : ∀ x, 0 ≤ F x) :
    0 ≤ (L.map F).sum :=
  List.sum_nonneg fun s hs => by
    obtain ⟨x,-,hx⟩ := List.mem_map.mp hs
    rw [← hx]
    exact h x

private theorem le_map_sum {L : List Site} {F : Site → ℝ} (h : ∀ x, 0 ≤ F x) {x : Site}
    (hx : x ∈ L) : F x ≤ (L.map F).sum :=
  List.single_le_sum (fun s hs => by
    obtain ⟨y,-,hy⟩ := List.mem_map.mp hs
    rw [← hy]
    exact h y) _ (List.mem_map_of_mem hx)

theorem weakPrice_nonneg (ha : 0 ≤ a) (hV : 0 ≤ V) :
    0 ≤ weakPrice J f X w a V :=
  add_nonneg (map_sum_nonneg fun _ => mul_nonneg ha (J.nonneg _))
    (mul_nonneg (inv_nonneg.mpr hV) (map_sum_nonneg fun _ =>
      map_sum_nonneg fun _ => mul_nonneg ha (J.nonneg _)))

theorem price_sum {c : ℝ} (ha : 0 ≤ a) (hU : 0 < U) (hV : 0 < V) (hc : 0 < c) (hc' : c ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hX : X.length ≤ m)
    (hp : ∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ U)
    (hv : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, J.visit x (f y) (f z) ≤ V * U)
    (hl : (c*U/4)^X.length ≤ J.read (Relative.Weak.pad f X))
    (hc₁ : ∀ z ∈ X, J.read (Relative.Weak.source X Y z t) ≤ C)
    (hf : ∀ z ∈ X, J.read (Relative.Weak.source X Y (f z) t) ≤ K) :
    c^m * (a * J.read (Relative.Weak.source X Y w t) * U) ≤
      Relative.Weak.overhead m * (C * V + K) * weakPrice J f X w a V := by
  have hn (x : Site) : 0 ≤ a * J.pair x w := mul_nonneg ha (J.nonneg _)
  have hn' (x y : Site) : 0 ≤ a * J.visit x w (f y) := mul_nonneg ha (J.nonneg _)
  have hin (x : Site) : 0 ≤ (X.map fun y => a * J.visit x w (f y)).sum :=
    map_sum_nonneg fun y => hn' x y
  have hS := map_sum_nonneg (L := X) hin
  have hS' := map_sum_nonneg (L := X) hn
  have hP := weakPrice_nonneg (J := J) (f := f) (X := X) (w := w) ha hV.le
  have r : Receiver J f X w a U V (weakPrice J f X w a V) := by
    refine ⟨ha,hU,hV.le,hP,hp,hv,fun z hz => (le_map_sum hn hz).trans ?_,fun x hx y hy => ?_⟩
    · unfold weakPrice
      exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hV.le) hS)
    · unfold weakPrice
      rw [mul_add,← mul_assoc,mul_inv_cancel₀ hV.ne',one_mul]
      exact ((le_map_sum (fun y => hn' x y) hy).trans (le_map_sum hin hx)).trans
        (le_add_of_nonneg_left (mul_nonneg hV.le hS'))
  exact split_price_ratio r hc hc' hC hK hX hl hc₁ hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
