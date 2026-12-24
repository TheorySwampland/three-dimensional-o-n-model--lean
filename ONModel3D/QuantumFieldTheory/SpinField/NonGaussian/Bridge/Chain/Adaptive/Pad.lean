module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Pad

/-! Pads whose dipoles keep only a fixed fraction c of the unit. The
off-diagonal tolerance shrinks by c^m, and the lower bound is the same
product with c U in place of U. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open Bridge.Arm Relative.Weak

variable {U c : ℝ} {J : Relative.Weak.State} {X : List Site} {f : Site → Site} {m : ℕ}

theorem pad_ratio (hc : 0 < c) (hc' : c ≤ 1) (hU : 0 < U) (hn : X.Nodup) (hm : X.length ≤ m)
    (hd : ∀ z ∈ X, c * U ≤ J.pair z (f z))
    (hp : ∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ U)
    (hq : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair z y ≤ U)
    (hs : ∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair (f z) (f y) ≤ c^m * small m * U) :
    (c*U/4)^X.length ≤ J.read (Relative.Weak.pad f X) := by
  induction X with
  | nil => simp [Relative.Weak.pad,J.one]
  | cons x X ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have hi (z : Site) (hz : z ∈ X) := List.mem_cons_of_mem x hz
    have he (z : Site) (hz : z ∈ X) : x ≠ z := fun h => hx (h.symm ▸ hz)
    rw [List.length_cons] at hm ⊢
    have hu := ih hn (by omega) (fun z hz => hd _ (hi z hz))
      (fun z hz y hy => hp _ (hi z hz) _ (hi y hy))
      (fun z hz y hy => hq _ (hi z hz) _ (hi y hy))
      (fun z hz y hy => hs _ (hi z hz) _ (hi y hy))
    have hcU : 0 < c * U := mul_pos hc hU
    have hl := mul_le_mul hu (hd x List.mem_cons_self) hcU.le (J.nonneg _)
    have hg := add_dipole (J := J) (f := f) (x := x) hU.le
      (fun z hz y hy => hp _ (hi z hz) _ (hi y hy))
      (fun z hz => hs _ List.mem_cons_self _ (hi z hz) (he _ hz))
      (fun z hz => hq _ (hi z hz) _ List.mem_cons_self (he _ hz).symm)
    have hk := small_le (show X.length < m by omega)
    have hcm : c^m ≤ c^(X.length+1) := pow_le_pow_of_le_one hc.le hc' (by omega)
    have ha : (X.length:ℝ) * X.length.factorial * (c^m * small m) ≤ c^(X.length+1) / 4^(X.length+1) := by
      calc (X.length:ℝ) * X.length.factorial * (c^m * small m)
          = c^m * ((X.length:ℝ) * X.length.factorial * small m) := by ring
        _ ≤ c^(X.length+1) * (1 / 4^(X.length+1)) :=
          mul_le_mul hcm hk (by have := small_pos m; positivity) (pow_pos hc _).le
        _ = _ := by ring
    have hb := mul_le_mul_of_nonneg_right ha (pow_pos hU (X.length+1)).le
    rw [div_pow] at hl ⊢
    have key : (c*U)^X.length / 4^X.length * (c*U) - (c*U)^(X.length+1) / 4^(X.length+1) * 3
        = (c*U)^(X.length+1) / 4^(X.length+1) := by
      rw [pow_succ,pow_succ (4:ℝ)]; field_simp; ring
    have hgap : (X.length:ℝ) * (X.length.factorial * U^X.length * (c^m * small m * U)) ≤
        (c*U)^(X.length+1) / 4^(X.length+1) * 3 := by
      have : (X.length:ℝ) * (X.length.factorial * U^X.length * (c^m * small m * U)) =
          (X.length:ℝ) * X.length.factorial * (c^m * small m) * U^(X.length+1) := by ring
      rw [this]
      refine hb.trans ?_
      rw [mul_pow]
      have h4 : (0:ℝ) < 4^(X.length+1) := by positivity
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h4]
      nlinarith [pow_pos hcU (X.length+1), pow_pos hc (X.length+1), pow_pos hU (X.length+1)]
    linarith only [hl,hg,hgap,key]

theorem pad_ratio_exists (hc : 0 < c) (hc' : c ≤ 1) (m : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {J : Relative.Weak.State} {f : Site → Site} {X : List Site} {U : ℝ}, 0 < U → X.Nodup →
      X.length ≤ m → (∀ z ∈ X, c * U ≤ J.pair z (f z)) → (∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ U) →
      (∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair z y ≤ U) →
      (∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair (f z) (f y) ≤ δ * U) →
      (c * U / 4)^X.length ≤ J.read (Relative.Weak.pad f X) :=
  ⟨c^m * small m,mul_pos (pow_pos hc m) (small_pos m),fun hU hn hm hd hp hq hs =>
    pad_ratio hc hc' hU hn hm hd hp hq hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
