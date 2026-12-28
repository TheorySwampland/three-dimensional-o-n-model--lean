module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple.Short
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.History

/-! Three separated near marks after a far double, in the bounded-ratio
regime of xy-cft/endpoint/fusion.md. For large separations a dyadic
auxiliary length resolves the local dipoles. Below the fixed cutoff,
opening the two far partners suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision (State)
open Collision.Fusion (A B Slope GoodAt)
open Collision.Fusion.Estimate (unit Apart far triple)
open Collision.Fusion.Estimate.Triple (OuterAt Remote cutoff layout in_box remote)

namespace Triple

variable {C K δ : ℝ}

private theorem long (ρ : Slope) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hδ : 0 < δ) :
    ∃ (L : ℕ) (D : ℝ), 0 < L ∧ 0 < D ∧
      ∀ {ν : State}, Active ν → ∀ {i j l : ℕ} {u v y z w : Site} {Y : Finset Site}, i+2 ≤ j → GoodAt ρ ν C i j →
      OuterAt ρ ν j K → Apart (2^i) δ u v Y → 4*L ≤ l → l ≤ 2^i →
      y ∈ Y → z ∈ Y → w ∈ Y → (l:ℝ) ≤ dist y z → (l:ℝ) ≤ dist y w → (l:ℝ) ≤ dist z w →
      triple ν (far (2^j)) u v y z w ≤ D * (A ν (2^j) * B ν (2^j)) *
        (((2:ℝ)^i)^ρ.val * unit ν (2^i) (2^j) * (l:ℝ)^(-ρ.val))^3 := by
  obtain ⟨M,hM,hdrop,hprep⟩ := prepare_at ρ K hK
  obtain ⟨L,hL,hLM,hLδ⟩ := cutoff M hδ
  obtain ⟨P,hP,hprice⟩ := price_at ρ C hC L hL
  obtain ⟨E,hE,he⟩ := exchange_at ρ K hK
  refine ⟨L, E * (9*P)^3, hL, by positivity, ?_⟩
  intro ν hν i j l u v y z w Y hij hgood ho h hll hlr hy hz hw hyz hyw hzw
  obtain ⟨k,hk,hk'⟩ := NearLeg.auxiliary_index hL hll
  have hki : k+2 ≤ i := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
    ((Nat.le_mul_of_pos_left _ hL).trans (hk.trans hlr))
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hll
  let m := P * (((2:ℝ)^i)^ρ.val * unit ν (2^i) (2^j)) * (l:ℝ)^(-ρ.val)
  obtain ⟨hb,hw',hd⟩ := hprice hν hgood hl hki hk'
  have hm : 0 < m := (hν.width_pos _ _).trans_le hb
  have h9 : m ≤ 9*m := le_mul_of_one_le_left hm.le (by norm_num)
  have hB : B ν (2^(k+2)/4) ≤ m := by
    rw [show (2:ℕ)^(k+2) / 4 = 2^k by rw [pow_add]; exact Nat.mul_div_cancel _ (by decide)]
    exact (Long.Range.self_le_dyadicWeight ..).trans hb
  have g := layout hij hM hLM hLδ hδ (by positivity) hk hlr h hy hz hw hyz hyw hzw
  have hkj := hki.trans (by omega : i ≤ j)
  have ht := he hν g ho hkj (hm.trans_le h9) (hw'.trans h9)
    (hd.trans (mul_le_mul_of_nonneg_left h9 (hν.A_pos (by positivity)).le))
    (hdrop hν _ (by positivity)) (hprep hν g ho hkj hB hw')
  refine ht.trans_eq ?_
  unfold m
  ring

private theorem bounded (ρ : Slope) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (L : ℕ) (hL : 0 < L) {e : ℝ} (he : 0 < e) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {ν : State}, Active ν → e ≤ B ν 1 →
      ∀ {i j l : ℕ} {u v y z w : Site} {Y : Finset Site}, i+2 ≤ j → GoodAt ρ ν C i j →
      OuterAt ρ ν j K → Apart (2^i) δ u v Y → 1 ≤ l → l ≤ 4*L →
      y ∈ Y → z ∈ Y → w ∈ Y →
      triple ν (far (2^j)) u v y z w ≤ D * (A ν (2^j) * B ν (2^j)) *
        (((2:ℝ)^i)^ρ.val * unit ν (2^i) (2^j) * (l:ℝ)^(-ρ.val))^3 := by
  let d := e / C * ((↑(4*L:ℕ):ℝ)^(-ρ.val))
  have hc := zero_lt_one.trans_le hC
  have hk := zero_lt_one.trans_le hK
  have hd : 0 < d :=
    mul_pos (div_pos he hc) (by positivity)
  refine ⟨120*K / d^3, by positivity, ?_⟩
  intro ν hν hfloor i j l u v y z w Y hij hgood ho h hl hll hy hz hw
  have hbox := in_box h hy hz hw
  have hr (t : Site) (ht : t ∈ [w,y,u]) : Remote j t := by
    exact remote hij (hbox t (by simp at ht ⊢; tauto))
  have ha := hν.A_pos (by positivity : 0 < (2:ℕ)^j)
  have hb : 0 < B ν (2^j) := hν.amplitude_pos _
  have ht := short hν (far (2^j)) u v y z w (K * A ν (2^j) * B ν (2^j))
    (by positivity) (fun a h₁ b h₂ => ho.both a b (hr a h₁) (hr b h₂))
  have hs : d ≤ ((2:ℝ)^i)^ρ.val * unit ν (2^i) (2^j) * (l:ℝ)^(-ρ.val) :=
    mul_le_mul ((div_le_div_of_nonneg_right hfloor hc.le).trans (hν.unit_floor_at hC hgood))
      (Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hll)
        (neg_nonpos.mpr (zero_le_one.trans ρ.property.1.le)))
      (by positivity) ((div_pos (hν.amplitude_pos _) hc).le.trans
        (hν.unit_floor_at hC hgood))
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hs 3)
    (by positivity : 0 ≤ 120*K / d^3 * (A ν (2^j) * B ν (2^j)))))
  field_simp
  exact le_of_eq (by ring)

end Triple

/-- The three-mark estimate for every charge exponent strictly between
one and two, with the corresponding magnetic exponent `3 - ρ.val`. -/
theorem triple (D₀ : ℝ) (ρ : Slope) : Triple D₀ ρ := by
  intro C hC δ hδ
  obtain ⟨K,hK,ho⟩ := Triple.outer_at D₀ ρ C hC
  obtain ⟨L,D,hL,hD,hd⟩ := Triple.long ρ hC hK hδ
  let e := Critical.Drop.axial (XY.freeState (betaChi / 2)) 1 ^ 2
  have he₀ : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  obtain ⟨E,_,he⟩ := Triple.bounded (δ := δ) ρ hC hK L hL he₀
  refine ⟨max D E,hD.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ho] with i hi
  intro β j hpair u v Y h l hl hlr y hy z hz w hw hyz hyw hzw
  let ν := XY.freeState β
  have hν : Active ν := Active.band β
  have hfloor : e ≤ B ν 1 := Ratio.floor β.property le_rfl
  have hij : i+2 ≤ j := by have := hpair.separated; omega
  have hgood := hpair.records
  have houter := hi β j hpair
  have ha := (Active.band β).A_pos (by positivity : 0 < (2:ℕ)^j)
  have hb : 0 < B (XY.freeState β) (2^j) := hν.amplitude_pos _
  have hu := (Active.band β).unit_pos (by positivity : 0 < (2:ℕ)^i) (by positivity : 0 < (2:ℕ)^j)
  rw [mul_assoc (max D E * _), ← mul_pow]
  rcases le_total (4*L) l with hll | hll
  · exact (hd hν hij hgood houter h hll hlr hy hz hw hyz hyw hzw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left D E) (by positivity))
        (by positivity))
  · exact (he hν hfloor hij hgood houter h hl hll hy hz hw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right D E) (by positivity))
        (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
