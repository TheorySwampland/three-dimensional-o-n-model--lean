module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Exterior

/-! First moments and upper limits along one diagonal of the heated rows.
Only the smaller-wall bound is needed to control the whole-state term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify

open Filter
open scoped Topology

variable {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {r S z x : ℕ → ℝ}
  {C M K Δ : ℝ} {n k : ℕ}

theorem upper {X Y Z : ℕ → ℝ} {A B : ℝ} (hx : ∀ i, 0 ≤ X i)
    (hy : IsBoundedUnder (· ≤ ·) atTop Y) (hz : IsBoundedUnder (· ≤ ·) atTop Z)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ᶠ i in atTop, X i ≤ A * Y i + B * Z i) :
    limsup X atTop ≤ A * limsup Y atTop + B * limsup Z atTop := by
  let ε (i : ℕ) := 1 / ((i:ℝ)+1)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := ((ht.const_add (limsup Y atTop)).const_mul A).add
    ((ht.const_add (limsup Z atTop)).const_mul B)
  rw [add_zero, add_zero] at hu
  apply ge_of_tendsto hu
  refine Eventually.of_forall fun j => limsup_le_of_le
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall hx)).isCoboundedUnder_le ?_
  have hp : 0 < ε j := by unfold ε; positivity
  filter_upwards [h, eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hp) hy,
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hp) hz] with i hi hv hw
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left hv.le ha)
    (mul_le_mul_of_nonneg_left hw.le hb))

theorem bounded {Y Z : ℕ → ℝ} (h : ∀ᶠ i in atTop, Y i ≤ C * Z i)
    (hc : 0 < C) (hz : IsBoundedUnder (· ≤ ·) atTop Z) :
    IsBoundedUnder (· ≤ ·) atTop Y := by
  obtain ⟨B, hB⟩ := hz
  change ∀ᶠ i in atTop, Z i ≤ B at hB
  exact isBoundedUnder_of_eventually_le
    ((h.and hB).mono fun _ hi => hi.1.trans (mul_le_mul_of_nonneg_left hi.2 hc.le))

theorem whole_bounded (h : ∀ᶠ i in atTop, Ready (L i) C M) (hC : 0 < C)
    (G : ℝ → ℝ) (hH : H.Inside) (hr : ∀ᶠ i in atTop, 1 ≤ r i ∧ r i ≤ x i)
    (hz : ∀ i, 0 ≤ z i) (hb : IsBoundedUnder (· ≤ ·) atTop
      (fun i => z i * (L i).cost G H (r i) (x i))) :
    IsBoundedUnder (· ≤ ·) atTop (fun i =>
      z i * fullPrediction (L i).β ((L i).radius (64*x i)) ((L i).probe G H (r i))) := by
  refine bounded ?_ (mul_pos hC hC) hb
  filter_upwards [h,hr] with i hi hh
  have hh' : x i ≤ 64*x i :=
    le_mul_of_one_le_left ((zero_le_one.trans hh.1).trans hh.2) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (hi.full hC G hH hh.1 hh.2 hh') (hz i)).trans_eq ?_
  ring

theorem Rate.bound (h : Rate L S Δ K n) (hK : 1 ≤ K)
    (hc : ∀ᶠ i in atTop, Ready (L i) C M) (hC : 0 < C) (hM : 0 < M)
    (G : ℝ → ℝ) (hH : H.Inside) {a : ℝ} (ha : 0 < a) (hk : max 7 n ≤ k)
    (hr : ∀ᶠ i in atTop, 1 ≤ r i ∧ r i ≤ a*S i)
    (hz : ∀ i, 0 ≤ z i) (hb : IsBoundedUnder (· ≤ ·) atTop
      (fun i => z i * (L i).cost G H (r i) (a*S i))) :
    limsup (fun i => z i * (L i).cost G H (r i) (2^k*(a*S i))) atTop ≤
      M*K * limsup (fun i => z i *
        fullPrediction (L i).β ((L i).radius (64*(a*S i))) ((L i).probe G H (r i))) atTop +
      M*K * ((2:ℝ)^k)^(-(4*Δ)) *
        limsup (fun i => z i * (L i).cost G H (r i) (a*S i)) atTop := by
  have hu := whole_bounded (x := fun i => a*S i) hc hC G hH hr hz hb
  refine upper (fun i => mul_nonneg (hz i) ((L i).cost_nonneg ..)) hu hb
    (by positivity) (by positivity) ?_
  filter_upwards [hc,hr,h a ha k (le_trans (le_max_right _ _) hk)] with i hi hh hs
  exact hi.first hM hK G hH hh.1 hh.2 (le_trans (le_max_left _ _) hk) (hz i) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify
end
