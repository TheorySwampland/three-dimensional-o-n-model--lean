module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Meeting

/-! Ordinary changes of endpoints on the remaining graph and the
full graph give both bridge estimates of the two-endpoint argument. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open Critical Filter NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

variable {β D c d K U a A : ℝ} {i j N t : ℕ} {z : Site}

structure Test (hb : 0 ≤ β) (K d : ℝ) (N i t : ℕ) (z : Site) (x y : ↥(box N)) : Prop where
  interior : Interior hb d N i t z
  reach : Reach hb K N i t z y
  full : (visit (freeGraph hb (box N)) 1 x y (cube z (11*t))).toReal * g β i ≤
    K * product (freeGraph hb (box N)) 1 x y (box (3*(11*t))) (place N z)

def Tests (hb : 0 ≤ β) (a A K d : ℝ) (N i j t : ℕ) : Prop :=
  ∀ z, ∀ x y : ↥(box N), (x.val,y.val) ∈ ends a A j z → Test hb K d N i t z x y

structure Input (D : ℝ) where
  B : ℕ
  L : ℕ
  a : ℝ
  A : ℝ
  K : ℝ
  d : ℝ
  radius : 0 < B
  inner : 0 < a
  pos : 0 < K
  lower : 0 < d
  detect : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
    i + L ≤ j → (2 : ℝ)^j * m β ≤ D → ∃ᶠ N in atTop, ∃ Z : Finset Site,
      (Z.card : ℝ) ≤ K * ((2 : ℝ)^j / 2^i)^3 ∧
      g β j ^ 2 ≤ K * ∑ z ∈ Z, meanHit (in_band hb).1.le a A N (B*2^i) j z ^ 2
  test : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
    i + L ≤ j → (2 : ℝ)^j * m β ≤ D →
      ∀ᶠ N in atTop, Tests (in_band hb).1.le a A K d N i j (B*2^i)
  split : ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
    i + L ≤ j → (2 : ℝ)^j * m β ≤ D → ∀ z, ∀ e ∈ ends a A j z,
      splitPair β (B*2^i) z e * relative β i ≤ K * g β j ^ 2 * relative β j

private theorem relay_bound (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hd : Density D c) (hc : 0 < c) (hd' : 0 < d)
    (hK : K ≤ U) (hC : 4 * slidingConstant / c ≤ U)
    (hU : 16 * (4 * slidingConstant / c)^2 / d ≤ U)
    (hm : (2 : ℝ)^j * m β ≤ D) (hij : i ≤ j) (hi : 2^i ≤ t)
    {s : ℕ} (hs : 1 ≤ s) (hp : (s : ℝ) + (↑(3*(11*t) : ℕ) : ℝ) ≤ a * 2^j)
    (ht : ∀ᶠ N in atTop, Tests (in_band hb).1.le a A K d N i j t) :
    ∀ᶠ N in atTop, ∀ z, ∀ e ∈ ends a A j z,
      hit (in_band hb).1.le N t z e ^ 2 * g β i ≤
        2*U^3 * hit (in_band hb).1.le N (11*t) z e * splitPair β t z e := by
  have hw := dyadic_mono (in_band hb) hij hm
  filter_upwards [ht,room a A j (3*t)] with N hT hN z e he
  obtain ⟨hx,hy,hf⟩ := hN z e he
  let x : ↥(box N) := ⟨e.1,hx⟩
  let y : ↥(box N) := ⟨e.2,hy⟩
  have h := hT z x y he
  have hx' : ¬ cube z (11*t) x := far (x := x) (z := z) (t := 11*t) hs (hp.trans (Finset.mem_filter.mp he).2.1.1)
  have ho := ordinary_of_interior (b := y) hb hd hc hd' hw hi hf h.interior h.reach hK hU
  exact free_relay (a := x) (b := y) hb hd hc hC hw hi hf hx' ho

private theorem outer_bound (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hd : Density D c) (hc : 0 < c) (hK : 0 ≤ K) {P : ℝ} (hP : 0 < P)
    (hm : (2 : ℝ)^j * m β ≤ D) {s : ℕ} (hs : 1 ≤ s) (hs' : s ≤ 2^j)
    (hj : (2 : ℝ)^j ≤ P*s) (hp : (s : ℝ) + (↑(3*(11*t) : ℕ) : ℝ) ≤ a * 2^j)
    (ht : ∀ᶠ N in atTop, Tests (in_band hb).1.le a A K d N i j t) :
    ∀ᶠ N in atTop, ∀ z, ∀ e ∈ ends a A j z,
      hit (in_band hb).1.le N (11*t) z e * g β i ≤
        (K * (pointDecayConstant * P^3 / c)^2) * g β j ^ 2 := by
  filter_upwards [ht,room a A j (3*(11*t))] with N hT hN z e he
  obtain ⟨hx,hy,hf⟩ := hN z e he
  let x : ↥(box N) := ⟨e.1,hx⟩
  let y : ↥(box N) := ⟨e.2,hy⟩
  obtain ⟨hu,hv⟩ := (Finset.mem_filter.mp he).2
  exact free_outer (a := x) (b := y) hb hd hc hK hP hm hs hs' hj hf
    (hp.trans hu.1) (hp.trans hv.1) (hT z x y he).full

theorem Input.meeting (h : Input D) (hd : Density D c) (hc : 0 < c) :
    Nonempty (Meeting D) := by
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt ((1 + 33 * (h.B : ℝ)) / h.a)
    (show (1:ℝ) < 2 by norm_num)
  have hp' := (div_le_iff₀' h.inner).mp hp.le
  let U := max h.K (max (4 * slidingConstant / c) (16 * (4 * slidingConstant / c)^2 / h.d))
  let V := h.K * (pointDecayConstant * ((2:ℝ)^p)^3 / c)^2
  let W := max h.K (max (2*U^3) V)
  have hK : h.K ≤ W := le_max_left _ _
  have hR : 2*U^3 ≤ W := le_trans (le_max_left ..) (le_max_right ..)
  have hO : V ≤ W := le_trans (le_max_right ..) (le_max_right ..)
  have hU : 4 * slidingConstant / c ≤ U := le_trans (le_max_left ..) (le_max_right ..)
  have hU' : 16 * (4 * slidingConstant / c)^2 / h.d ≤ U :=
    le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨⟨h.B,max h.L p,h.a,h.A,W,h.radius,h.inner,h.pos.trans_le hK,?_,?_,?_,?_⟩⟩
  · intro β hb i j hij hm
    refine (h.detect β hb i j (by omega) hm).mono ?_
    rintro N ⟨Z,hZ,hg⟩
    exact ⟨Z,hZ.trans (mul_le_mul_of_nonneg_right hK (by positivity)),
      hg.trans (mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  · intro β hb i j hij hm
    obtain ⟨s,hs,_,_,hz⟩ := separation (i := i) (j := j) hp' (by omega)
    have ht := relay_bound hb hd hc h.lower (le_max_left _ _) hU hU' hm
      (show i ≤ j by omega) (Nat.le_mul_of_pos_left (2^i) h.radius) hs hz
      (h.test β hb i j (by omega) hm)
    filter_upwards [ht] with N hN z e he
    exact (hN z e he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR (hit_nonneg _)) (splitPair_nonneg (in_band hb).1.le))
  · intro β hb i j hij hm
    obtain ⟨s,hs,hs',hj,hz⟩ := separation (i := i) (j := j) hp' (by omega)
    have ht := outer_bound hb hd hc h.pos.le (by positivity) hm hs hs' hj hz
      (h.test β hb i j (by omega) hm)
    filter_upwards [ht] with N hN z e he
    exact (hN z e he).trans (mul_le_mul_of_nonneg_right hO (sq_nonneg _))
  · intro β hb i j hij hm z e he
    exact (h.split β hb i j (by omega) hm z e he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (sq_nonneg _)) (relative_pos (in_band hb).1 _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
