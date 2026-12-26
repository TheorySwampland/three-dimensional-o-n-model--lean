module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Short

/-! Three separated near marks after a far double, in the bounded-ratio
regime of xy-cft/endpoint/fusion.md. For large separations a dyadic
auxiliary length resolves the local dipoles. Below the fixed cutoff,
opening the two far partners suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate

open Filter NonGaussian

namespace Triple

variable {ν : State} {C K δ : ℝ}

private theorem long (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hδ : 0 < δ) :
    ∃ (L : ℕ) (D : ℝ), 0 < L ∧ 0 < D ∧
      ∀ {i j l : ℕ} {u v y z w : Site} {Y : Finset Site}, i+2 ≤ j → GoodAt ρ ν C i j →
      OuterAt ρ ν j K → Apart (2^i) δ u v Y → 4*L ≤ l → l ≤ 2^i →
      y ∈ Y → z ∈ Y → w ∈ Y → (l:ℝ) ≤ dist y z → (l:ℝ) ≤ dist y w → (l:ℝ) ≤ dist z w →
      triple ν (far (2^j)) u v y z w ≤ D * (A ν (2^j) * B ν (2^j)) *
        (((2:ℝ)^i)^ρ.val * unit ν (2^i) (2^j) * (l:ℝ)^(-ρ.val))^3 := by
  obtain ⟨M,hM,hdrop,hprep⟩ := prepare_at ρ hν K hK
  obtain ⟨L,hL,hLM,hLδ⟩ := cutoff M hδ
  obtain ⟨P,hP,hprice⟩ := price_at ρ hν C hC L hL
  obtain ⟨E,hE,he⟩ := exchange_at ρ hν K hK
  refine ⟨L, E * (9*P)^3, hL, by positivity, ?_⟩
  intro i j l u v y z w Y hij hgood ho h hll hlr hy hz hw hyz hyw hzw
  obtain ⟨k,hk,hk'⟩ := NearLeg.auxiliary_index hL hll
  have hki : k+2 ≤ i := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
    ((Nat.le_mul_of_pos_left _ hL).trans (hk.trans hlr))
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hll
  let m := P * (((2:ℝ)^i)^ρ.val * unit ν (2^i) (2^j)) * (l:ℝ)^(-ρ.val)
  obtain ⟨hb,hw',hd⟩ := hprice hgood hl hki hk'
  have hm : 0 < m := (NearLeg.width_pos hν _ _).trans_le hb
  have h9 : m ≤ 9*m := le_mul_of_one_le_left hm.le (by norm_num)
  have hB : B ν (2^(k+2)/4) ≤ m := by
    rw [show (2:ℕ)^(k+2) / 4 = 2^k by rw [pow_add]; exact Nat.mul_div_cancel _ (by decide)]
    exact (Long.Range.self_le_dyadicWeight ..).trans hb
  have g := layout hij hM hLM hLδ hδ (by positivity) hk hlr h hy hz hw hyz hyw hzw
  have hkj := hki.trans (by omega : i ≤ j)
  have ht := he g ho hkj (hm.trans_le h9) (hw'.trans h9)
    (hd.trans (mul_le_mul_of_nonneg_left h9 (A_pos hν (by positivity)).le))
    (hdrop _ (by positivity)) (hprep g ho hkj hB hw')
  refine ht.trans_eq ?_
  unfold m
  ring

private theorem bounded (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (L : ℕ) (hL : 0 < L) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {i j l : ℕ} {u v y z w : Site} {Y : Finset Site}, i+2 ≤ j → GoodAt ρ ν C i j →
      OuterAt ρ ν j K → Apart (2^i) δ u v Y → 1 ≤ l → l ≤ 4*L →
      y ∈ Y → z ∈ Y → w ∈ Y →
      triple ν (far (2^j)) u v y z w ≤ D * (A ν (2^j) * B ν (2^j)) *
        (((2:ℝ)^i)^ρ.val * unit ν (2^i) (2^j) * (l:ℝ)^(-ρ.val))^3 := by
  obtain ⟨F,hF,hf⟩ := short hν
  let d := B ν 1 / C * ((↑(4*L:ℕ):ℝ)^(-ρ.val))
  have hc := zero_lt_one.trans_le hC
  have hk := zero_lt_one.trans_le hK
  have hd : 0 < d :=
    mul_pos (div_pos (Qualification.amplitude_pos hν _) hc) (by positivity)
  refine ⟨F*K / d^3, by positivity, ?_⟩
  intro i j l u v y z w Y hij hgood ho h hl hll hy hz hw
  have hbox := in_box h hy hz hw
  have hr (t : Site) (ht : t ∈ [w,y,u]) : Remote j t := by
    exact remote hij (hbox t (by simp at ht ⊢; tauto))
  have ha := A_pos hν (by positivity : 0 < (2:ℕ)^j)
  have hb : 0 < B ν (2^j) := Qualification.amplitude_pos hν _
  have ht := hf (far (2^j)) u v y z w (K * A ν (2^j) * B ν (2^j))
    (by positivity) (fun a h₁ b h₂ => ho.both a b (hr a h₁) (hr b h₂))
  have hs : d ≤ ((2:ℝ)^i)^ρ.val * unit ν (2^i) (2^j) * (l:ℝ)^(-ρ.val) :=
    mul_le_mul (unit_floor_at hν hC hgood)
      (Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hll)
        (neg_nonpos.mpr (zero_le_one.trans ρ.property.1.le)))
      (by positivity) ((div_pos (Qualification.amplitude_pos hν _) hc).le.trans
        (unit_floor_at hν hC hgood))
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hs 3)
    (by positivity : 0 ≤ F*K / d^3 * (A ν (2^j) * B ν (2^j)))))
  field_simp
  exact le_of_eq (by ring)

end Triple

/-- The three-mark estimate for every charge exponent strictly between
one and two, with the corresponding magnetic exponent `3 - ρ.val`. -/
theorem tripleBound_at (ρ : Slope) {ν : State} (hν : IsFreeBoundaryState betaChi ν) :
    TripleBoundAt ρ ν := by
  intro C hC δ hδ
  obtain ⟨K,hK,ho⟩ := Triple.outer_at ρ hν C hC
  obtain ⟨L,D,hL,hD,hd⟩ := Triple.long ρ hν hC hK hδ
  obtain ⟨E,_,he⟩ := Triple.bounded (δ := δ) ρ hν hC hK L hL
  refine ⟨max D E,hD.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ho] with i hi
  intro j hij hgood u v Y h l hl hlr y hy z hz w hw hyz hyw hzw
  have houter := hi j hij hgood
  have ha := A_pos hν (by positivity : 0 < (2:ℕ)^j)
  have hb : 0 < B ν (2^j) := Qualification.amplitude_pos hν _
  have hu := unit_pos hν (by positivity : 0 < (2:ℕ)^i) (by positivity : 0 < (2:ℕ)^j)
  rw [mul_assoc (max D E * _), ← mul_pow]
  rcases le_total (4*L) l with hll | hll
  · exact (hd hij hgood houter h hll hlr hy hz hw hyz hyw hzw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left D E) (by positivity))
        (by positivity))
  · exact (he hij hgood houter h hl hll hy hz hw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right D E) (by positivity))
        (by positivity))

/-- Uniform three-mark charge bound with the dyadic exponent 7/4.
The constants do not depend on the two radii or the marked positions. -/
theorem tripleBound {ν : State} (hν : IsFreeBoundaryState betaChi ν) : TripleBound ν := by
  intro C hC δ hδ
  obtain ⟨D,hD,hd⟩ := tripleBound_at Slope.base hν C hC δ hδ
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with i hi j hij hg u v Y h
  exact hi j hij hg.at_base u v Y h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate
